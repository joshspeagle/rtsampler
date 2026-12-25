import RTS.Collapse.RankTwoThree.RankThreeTestFunction
import RTS.Collapse.LowRankNoise.CollapseLimitSemigroup

/-!
# Collapse for noise of rank `k ≥ 3` and a small data score, main theorems (paper: `res:collapse-three`)

`collapse` for laws that the generator annihilates and `collapse_limit` for weak limits of stationary laws of the chain. `RankSemigroup` has
the limit semigroup and an example for every rank `k ≥ 3`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace NNReal ContDiff

namespace RTS.RankCollapse

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankFrame RankTest RankReal RankThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

section bounds
variable {c m M : ℝ} {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ}

theorem weight_facts (hc : 0 < c) (hm0 : 0 < m) (hn : ContDiff ℝ 1 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2) (h0 : Ln x₀ = 0) (x : E) :
    0 < wt V (c / 2) Ln x ∧ wt V (c / 2) Ln x ≤ 1 ∧
      wt V (c / 2) Ln x ^ 2 * (c * m * ‖disp x₀ x‖ ^ 2) ≤ 1 - wt V (c / 2) Ln x ^ 2 ∧
      exp (-(M / m * (c * m * ‖disp x₀ x‖ ^ 2))) ≤ wt V (c / 2) Ln x ^ 2 := by
  obtain ⟨r1, r2⟩ := ray hn gn hm hM (Vᗮ.orthogonalProjectionOnto x)
  have e1 : ‖Vᗮ.orthogonalProjectionOnto x - x₀‖ = ‖disp x₀ x‖ := by rw [disp_eq]; rfl
  rw [e1, h0, zero_add] at r1 r2
  obtain ⟨y, hy⟩ : ∃ y, y = ‖disp x₀ x‖ ^ 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy] at r1 r2 ⊢
  obtain ⟨l, hl⟩ : ∃ l, l = Ln (Vᗮ.orthogonalProjectionOnto x) := ⟨_, rfl⟩
  rw [← hl] at r1 r2
  have l0 : 0 ≤ l := le_trans (by positivity) r1
  have e2 : wt V (c / 2) Ln x ^ 2 = exp (-(2 * c * l)) := by
    rw [wt, ← hl, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have a1 : c * m * y ≤ 2 * c * l := by nlinarith
  refine ⟨exp_pos _, ?_, ?_, ?_⟩
  · rw [wt, ← hl, exp_le_one_iff]
    have : 0 ≤ 2 * (c / 2) * l := by positivity
    linarith
  · rw [e2]
    have h1 : exp (-(2 * c * l)) ≤ exp (-(c * m * y)) := exp_le_exp.mpr (by linarith)
    have h2 := add_one_le_exp (c * m * y)
    have h3 : exp (-(c * m * y)) * (c * m * y + 1) ≤ 1 := by
      calc _ ≤ exp (-(c * m * y)) * exp (c * m * y) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have h4 : 0 ≤ c * m * y := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ c * m * y + 1)
    linarith
  · rw [e2, exp_le_exp]
    have : M / m * (c * m * y) = 2 * c * (M / 2 * y) := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ 2 * c)
    linarith

theorem dd_eq (c δ : ℝ) (Ln : Vᗮ → ℝ) (z : E × E) :
    dd V c δ Ln z = 1 + δ - wt V (c / 2) Ln z.1 ^ 2 * (1 - qd Vᗮ z.2) := by rw [dd]; ring

theorem dd_lower {δ : ℝ} (h1 : ∀ x, wt V (c / 2) Ln x ≤ 1) (z : E × E) : δ ≤ dd V c δ Ln z := by
  rw [dd_eq]
  have a0 : 0 < wt V (c / 2) Ln z.1 := exp_pos _
  have a1 : wt V (c / 2) Ln z.1 ^ 2 ≤ 1 := by nlinarith [h1 z.1]
  have a2 : 0 ≤ qd Vᗮ z.2 := qd_nonneg _
  have a3 : 0 ≤ wt V (c / 2) Ln z.1 ^ 2 * qd Vᗮ z.2 := by positivity
  linarith

theorem contDiff_tf (c : ℝ) {δ : ℝ} (ε : ℝ) (hn : ContDiff ℝ 3 Ln) (δ0 : 0 < δ) (x₀ : Vᗮ)
    (h1 : ∀ x, wt V (c / 2) Ln x ≤ 1) : ContDiff ℝ 3 (tf c δ ε Ln x₀) := by
  have c1 : ContDiff ℝ 3 fun z : E × E => wt V (c / 2) Ln z.1 := (contDiff_wt (c / 2) hn).comp contDiff_fst
  have c2 : ContDiff ℝ 3 fun z : E × E => qd Vᗮ z.2 := contDiff_qd.comp contDiff_snd
  have c3 : ContDiff ℝ 3 fun z : E × E => ⟪z.2, disp x₀ z.1⟫ :=
    contDiff_snd.inner ℝ ((contDiff_disp x₀).comp contDiff_fst)
  have p : ∀ z, 0 < dd V c δ Ln z := fun z => δ0.trans_le (dd_lower h1 z)
  have c4 : ContDiff ℝ 3 (dd V c δ Ln) :=
    contDiff_const.add (contDiff_const.mul ((c1.mul c1).mul (contDiff_const.add (contDiff_const.mul c2))))
  have c5 : ContDiff ℝ 3 fun z => √(dd V c δ Ln z) := c4.sqrt fun z => (p z).ne'
  exact contDiff_const.mul (c5.add (contDiff_const.mul ((c1.mul c3).mul (c5.inv fun z => (Real.sqrt_pos.mpr (p z)).ne'))))

variable {τ r : ℝ} {sd : V → V}

/-- The lower bound for the generator on the test function. -/
theorem tf_lower (hc : 0 < c) (hm0 : 0 < m) (hmM : m ≤ M) (hγ : 0 < rate c τ r) (hk : 3 ≤ Module.finrank ℝ V)
    (hn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2) (h0 : Ln x₀ = 0)
    (hb : ∀ x, c * ‖sd x‖ ≤ kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V)) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (z : Phase E) :
    kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V) / 2 * (wt V (c / 2) Ln z.1 ^ 2 * qd Vᗮ (z.2 : E)) -
      kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V) * (2 + aa (rate c τ r) √(c * m) (Module.finrank ℝ V)) * √δ ≤
      gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection)
        (tf c δ (kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V)) Ln x₀) (up z) := by
  have hω : 0 < √(c * m) := Real.sqrt_pos.mpr (by positivity)
  have ω2 : √(c * m) ^ 2 = c * m := Real.sq_sqrt (by positivity)
  have hΛ : 0 < M / m := div_pos (hm0.trans_le hmM) hm0
  have hk' : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hk
  obtain ⟨w0, w1, w2, w3⟩ := weight_facts (V := V) hc hm0 (hn.of_le (by norm_num)) gn hm hM h0 z.1
  have D0 := dd_lower (V := V) (c := c) (δ := δ) (fun x => (weight_facts (V := V) hc hm0 (hn.of_le (by norm_num)) gn hm hM h0 x).2.1)
    (z.1, (z.2 : E))
  have hS : dd V c δ Ln (z.1, (z.2 : E)) = √(dd V c δ Ln (z.1, (z.2 : E))) ^ 2 := (Real.sq_sqrt (δ0.le.trans D0)).symm
  have S0 : 0 < √(dd V c δ Ln (z.1, (z.2 : E))) := Real.sqrt_pos.mpr (δ0.trans_le D0)
  have ha : 1 - qd Vᗮ (z.2 : E) = qd V (z.2 : E) := by
    have h1 := one_sub_qd (V := V) (norm_dir z.2)
    rw [← qd_eq] at h1
    linarith
  rw [tf_gen c τ r _ sd hn gn x₀ z S0 hS rfl rfl ha rfl rfl rfl, ← hS]
  have b0 : 0 ≤ qd Vᗮ (z.2 : E) := qd_nonneg _
  have b1 : qd Vᗮ (z.2 : E) ≤ 1 := by linarith [qd_nonneg (V := V) (z.2 : E)]
  have key := @rank3 (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V) δ (qd Vᗮ (z.2 : E)) (wt V (c / 2) Ln z.1)
    ⟪(z.2 : E), disp x₀ z.1⟫ (-(c * ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), disp x₀ z.1⟫))
    (c * ⟪(z.2 : E), (sd (V.orthogonalProjectionOnto z.1) : E)⟫) (‖disp x₀ z.1‖ ^ 2) (dd V c δ Ln (z.1, (z.2 : E)))
    hγ hω hΛ hk' δ0 b0 b1 w0 w1 ?_ (by positivity) ?_ ?_ (by rw [ω2]; exact w2)
    (by rw [ω2]; exact w3) (dd_eq c δ Ln _)
  · obtain ⟨κ, hκ⟩ : ∃ κ, κ = kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V) := ⟨_, rfl⟩
    have κ0 : 0 < κ := by rw [hκ]; exact kap_pos hγ hω hΛ (by linarith)
    obtain ⟨A, hA⟩ : ∃ A, A = aa (rate c τ r) √(c * m) (Module.finrank ℝ V) := ⟨_, rfl⟩
    have A1 : 1 ≤ A := by rw [hA]; exact one_le_aa hγ hω (by linarith)
    rw [← hκ, ← hA] at key ⊢
    rw [le_div_iff₀ S0]
    refine le_trans ?_ key
    obtain ⟨R, hR⟩ : ∃ R, R = √(dd V c δ Ln (z.1, (z.2 : E))) := ⟨_, rfl⟩
    have R1 : √δ ≤ R := by rw [hR]; exact Real.sqrt_le_sqrt D0
    have R2 : R ≤ 2 := by
      rw [hR, Real.sqrt_le_left (by norm_num), dd_eq]
      have : 0 ≤ wt V (c / 2) Ln z.1 ^ 2 * (1 - qd Vᗮ (z.2 : E)) := mul_nonneg (sq_nonneg _) (by linarith)
      change 1 + δ - wt V (c / 2) Ln z.1 ^ 2 * (1 - qd Vᗮ (z.2 : E)) ≤ 2 ^ 2
      linarith
    rw [← hR]
    obtain ⟨P, hP⟩ : ∃ P, P = wt V (c / 2) Ln z.1 ^ 2 * qd Vᗮ (z.2 : E) := ⟨_, rfl⟩
    have P0 : 0 ≤ P := by rw [hP]; positivity
    rw [← hP]
    have d1 : δ ≤ √δ * R := by
      calc δ = √δ * √δ := (Real.mul_self_sqrt δ0.le).symm
        _ ≤ √δ * R := mul_le_mul_of_nonneg_left R1 (Real.sqrt_nonneg _)
    have d2 := mul_le_mul_of_nonneg_left d1 (by positivity : 0 ≤ κ * (2 + A))
    have d3 := mul_le_mul_of_nonneg_left R2 (by positivity : 0 ≤ κ / 2 * P)
    linarith
  · have h1 := abs_real_inner_le_norm (z.2 : E) (sd (V.orthogonalProjectionOnto z.1) : E)
    rw [norm_dir, one_mul] at h1
    rw [abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans (hb _)
  · have h1 : ⟪(z.2 : E), disp x₀ z.1⟫ = ⟪Vᗮ.starProjection (z.2 : E), disp x₀ z.1⟫ := by
      rw [symm_proj, Vᗮ.starProjection_eq_self_iff.mpr (disp_mem x₀ z.1)]
    have h2 := abs_real_inner_le_norm (Vᗮ.starProjection (z.2 : E)) (disp x₀ z.1)
    rw [h1, qd_eq, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  · rw [ω2]
    have h1 := hm (Vᗮ.orthogonalProjectionOnto z.1)
    have e1 : ‖Vᗮ.orthogonalProjectionOnto z.1 - x₀‖ = ‖disp x₀ z.1‖ := by rw [disp_eq]; rfl
    have e2 : ⟪Vᗮ.orthogonalProjectionOnto z.1 - x₀, sn (Vᗮ.orthogonalProjectionOnto z.1)⟫ =
        ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), disp x₀ z.1⟫ := by rw [real_inner_comm, disp_eq]; rfl
    rw [e1, e2] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith

/-- The test function is bounded on the phase space. -/
theorem tf_bound (hc : 0 < c) (hm0 : 0 < m) (hn : ContDiff ℝ 1 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2) (h0 : Ln x₀ = 0)
    {δ ε : ℝ} (ε0 : 0 ≤ ε) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (z : Phase E) :
    |tf c δ ε Ln x₀ (up z)| ≤ 2 + ε * ((1 + 1 / (c * m)) * (√δ)⁻¹) := by
  have wf := fun x => weight_facts (V := V) hc hm0 hn gn hm hM h0 x
  obtain ⟨w0, w1, w2, -⟩ := wf z.1
  have D0 := dd_lower (V := V) (c := c) (δ := δ) (fun x => (wf x).2.1) (z.1, (z.2 : E))
  change |(-1) * (√(dd V c δ Ln (z.1, (z.2 : E))) + ε * ((wt V (c / 2) Ln z.1 * ⟪(z.2 : E), disp x₀ z.1⟫) *
    (√(dd V c δ Ln (z.1, (z.2 : E))))⁻¹))| ≤ _
  obtain ⟨R, hR⟩ : ∃ R, R = √(dd V c δ Ln (z.1, (z.2 : E))) := ⟨_, rfl⟩
  have R1 : √δ ≤ R := by rw [hR]; exact Real.sqrt_le_sqrt D0
  have sδ : 0 < √δ := Real.sqrt_pos.mpr δ0
  have ha : 1 - qd Vᗮ (z.2 : E) = qd V (z.2 : E) := by
    have h1 := one_sub_qd (V := V) (norm_dir z.2)
    rw [← qd_eq] at h1
    linarith
  have R2 : R ≤ 2 := by
    rw [hR, Real.sqrt_le_left (by norm_num), dd_eq, ha]
    have : 0 ≤ wt V (c / 2) Ln z.1 ^ 2 * qd V (z.2 : E) := mul_nonneg (sq_nonneg _) (qd_nonneg _)
    change 1 + δ - wt V (c / 2) Ln z.1 ^ 2 * qd V (z.2 : E) ≤ 2 ^ 2
    linarith
  rw [← hR]
  have h2 : |wt V (c / 2) Ln z.1 * ⟪(z.2 : E), disp x₀ z.1⟫| ≤ 1 + 1 / (c * m) := by
    have h1 := abs_real_inner_le_norm (z.2 : E) (disp x₀ z.1)
    rw [norm_dir, one_mul] at h1
    rw [abs_mul, abs_of_pos w0]
    have h3 : wt V (c / 2) Ln z.1 * |⟪(z.2 : E), disp x₀ z.1⟫| ≤ wt V (c / 2) Ln z.1 * ‖disp x₀ z.1‖ :=
      mul_le_mul_of_nonneg_left h1 w0.le
    have h4 : (wt V (c / 2) Ln z.1 * ‖disp x₀ z.1‖) ^ 2 ≤ 1 / (c * m) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (wt V (c / 2) Ln z.1)]
    nlinarith [sq_nonneg (wt V (c / 2) Ln z.1 * ‖disp x₀ z.1‖ - 1)]
  rw [abs_mul, abs_neg, abs_one, one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (sδ.le.trans R1)]; exact R2
  · rw [abs_mul, abs_of_nonneg ε0, abs_mul, abs_inv, abs_of_pos (sδ.trans_le R1)]
    refine mul_le_mul_of_nonneg_left ?_ ε0
    exact mul_le_mul h2 (inv_anti₀ sδ R1) (inv_nonneg.mpr (sδ.le.trans R1)) (by positivity)

end bounds

section main
variable [MeasurableSpace E] [BorelSpace E] {c τ r m M : ℝ} {sd : V → V} {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ}

/-- `res:collapse-three` for `k ≥ 3`: if `c sup |s_data| ≤ κ`, the direction lies in `V` almost surely under every finite law that the
generator annihilates. -/
theorem carried_dir (hc : 0 < c) (hγ : 0 < rate c τ r) (hk : 3 ≤ Module.finrank ℝ V) (hs : Continuous sd)
    (hn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) (hm0 : 0 < m) (hmM : m ≤ M)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2)
    (hb : ∀ x, c * ‖sd x‖ ≤ kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V))
    {μ : Measure (Phase E)} [IsFiniteMeasure μ] (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) :
    ∀ᵐ z ∂μ, (z.2 : E) ∈ V := by
  obtain ⟨L, hL⟩ : ∃ L : Vᗮ → ℝ, L = fun x => Ln x - Ln x₀ := ⟨_, rfl⟩
  have L3 : ContDiff ℝ 3 L := by rw [hL]; exact hn.sub contDiff_const
  have gL : ∀ x w, fderiv ℝ L x w = -⟪sn x, w⟫ := fun x w => by rw [hL, fderiv_sub_const, gn]
  have L0 : L x₀ = 0 := by rw [hL]; exact sub_self _
  have hω : 0 < √(c * m) := Real.sqrt_pos.mpr (by positivity)
  have hΛ : 0 < M / m := div_pos (hm0.trans_le hmM) hm0
  have k0 : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
  have κ0 := kap_pos hγ hω hΛ k0
  have A1 := one_le_aa hγ hω k0
  have cn : Continuous sn := continuous_score (hn.of_le (by norm_num)) gn
  have cs : Continuous (score V sd sn) := by unfold score; fun_prop
  have cw : Continuous (wt V (c / 2) L) := (contDiff_wt (c / 2) L3).continuous
  have cq : Continuous (qd Vᗮ : E → ℝ) := (contDiff_qd (n := 0)).continuous
  have wf := fun x => weight_facts (V := V) hc hm0 (L3.of_le (by norm_num)) gL hm hM L0 x
  have key := null_of_lyap (lam := 1 / 2) (c := c) (τ := τ) cs (continuous_const (y := r • V.starProjection)) h
    (W := fun z : Phase E => kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V) / 2 *
      (wt V (c / 2) L z.1 ^ 2 * qd Vᗮ (z.2 : E))) (by fun_prop)
    (fun z => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (qd_nonneg _))) fun η hη => by
      obtain ⟨C, hC⟩ : ∃ C, C = kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V) *
        (2 + aa (rate c τ r) √(c * m) (Module.finrank ℝ V)) := ⟨_, rfl⟩
      have C0 : 0 < C := by rw [hC]; positivity
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 ((η / C) ^ 2) := ⟨_, rfl⟩
      have δ0 : 0 < δ := by rw [hδ]; positivity
      have δ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
      have δ2 : C * √δ ≤ η := by
        have h1 : √δ ≤ η / C := by
          rw [Real.sqrt_le_left (by positivity), hδ]; exact min_le_right _ _
        calc C * √δ ≤ C * (η / C) := mul_le_mul_of_nonneg_left h1 C0.le
          _ = η := by field_simp
      refine ⟨tf c δ (kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V)) L x₀, contDiff_tf c _ L3 δ0 x₀ fun x => (wf x).2.1,
        ⟨_, fun z => tf_bound hc hm0 (L3.of_le (by norm_num)) gL hm hM L0 κ0.le δ0 δ1 z⟩, fun z => ?_⟩
      have h2 := tf_lower hc hm0 hmM hγ hk L3 gL hm hM L0 hb δ0 δ1 z
      rw [← hC] at h2
      exact le_trans (by linarith) h2
  filter_upwards [key] with z hz
  have h1 : qd Vᗮ (z.2 : E) = 0 := by
    rcases mul_eq_zero.mp hz with h1 | h1
    · linarith
    · exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (wf z.1).1.ne')
  rw [qd_eq] at h1
  have h2 : Vᗮ.starProjection (z.2 : E) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  have h3 := Submodule.starProjection_add_starProjection_orthogonal (K := V) (z.2 : E)
  rw [h2, add_zero] at h3
  rw [← h3]; exact (V.orthogonalProjectionOnto _).2

/-- **`res:collapse-three` for `k ≥ 3` and a small data score.** Let `m |y|² ≤ -y·s_null(x₀ + y) ≤ M |y|²`. If
`c sup |s_data| ≤ κ`, where `κ > 0` depends on `γ_𝓜`, `k`, `c m` and `c M` only, then every finite law that the generator
annihilates is carried by `𝓜`. -/
theorem collapse (hc : 0 < c) (hγ : 0 < rate c τ r) (hk : 3 ≤ Module.finrank ℝ V) (hs : Continuous sd)
    (hn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) (hm0 : 0 < m) (hmM : m ≤ M)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2)
    (hb : ∀ x, c * ‖sd x‖ ≤ kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V))
    {μ : Measure (Phase E)} [IsFiniteMeasure μ] (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) :
    ∀ᵐ z ∂μ, z ∈ man V sn := by
  have h1 := carried_dir hc hγ hk hs hn gn hm0 hmM hm hM hb h
  filter_upwards [h1, carried_null hc.ne' hs (continuous_score (hn.of_le (by norm_num)) gn) h1 h] with z h2 h3
  exact ⟨h2, h3⟩

/-- The same for weak limits of stationary laws of the chain as the step size tends to zero. -/
theorem collapse_limit (hc : 0 < c) (hγ : 0 < rate c τ r) (hk : 3 ≤ Module.finrank ℝ V) (hs : Continuous sd)
    (hn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) (hm0 : 0 < m) (hmM : m ≤ M)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2)
    (hb : ∀ x, c * ‖sd x‖ ≤ kap (rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V))
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < h i) (hl : Tendsto h l (𝓝 0))
    {μ : ι → ProbabilityMeasure (Phase E)} {ν : ProbabilityMeasure (Phase E)}
    (st : ∀ᶠ i in l, Stat (step KK (score V sd sn) (fun _ => r • V.starProjection) c τ (h i))
      (μ i : Measure (Phase E))) (lim : Tendsto μ l (𝓝 ν)) :
    ∀ᵐ z ∂(ν : Measure (Phase E)), z ∈ man V sn := by
  have cn : Continuous sn := continuous_score (hn.of_le (by norm_num)) gn
  have cs : Continuous (score V sd sn) := by unfold score; fun_prop
  exact collapse hc hγ hk hs hn gn hm0 hmM hm hM hb fun f hf kf =>
    weak_limit measurable_KK shear_KK cs continuous_const c τ h0 hl st lim hf kf

end main

end RTS.RankCollapse
