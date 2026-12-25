import RTS.Collapse.RankTwoThree.StrongScoreFunctions
import RTS.Collapse.RankTwoThree.StrongScoreTestInequality

/-!
# The test function for a product target (paper: `res:collapse-three`, unbounded data scores)

`Model.lower`: at every point the generator on the bounded test function is at least
`γ F² V^{β-1} (1 + e) ((β ρ / 2) U - δ)` with `V = U + δ`, `β = ε² / 360` and `ρ = ε² / (8 k Λ²)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankStrongModel

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankFrame RankThree RankStrongReal RankStrongWeight RankStrongStar RankStrongFrame RankStrongFactor
  RankStrongGen RankStrongTest RankStrongMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

section score
variable {sd : V → V} {sn : Vᗮ → Vᗮ}

theorem score_eq (x : E) : score V sd sn x = em sd x + em sn x := rfl

theorem inner_zero (x y : E) : ⟪em sd x, em sn y⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (em_mem sd x) (em_mem sn y)

theorem proj_score (x : E) : V.starProjection (score V sd sn x) = em sd x := by
  rw [score_eq, map_add, V.starProjection_eq_self_iff.mpr (em_mem sd x),
    V.starProjection_apply_eq_zero_iff.mpr (em_mem sn x), add_zero]

theorem norm_score (x : E) : ‖score V sd sn x‖ ^ 2 = ‖em sd x‖ ^ 2 + ‖em sn x‖ ^ 2 := by
  rw [score_eq, norm_add_sq_real, inner_zero]; ring

theorem d_score (hs : ContDiff ℝ 1 sd) (hn : ContDiff ℝ 1 sn) (x u : E) :
    fderiv ℝ (score V sd sn) x u = fderiv ℝ (em sd) x u + fderiv ℝ (em sn) x u := by
  have h1 := ((contDiff_em hs).differentiable one_ne_zero x).hasFDerivAt
  have h2 := ((contDiff_em hn).differentiable one_ne_zero x).hasFDerivAt
  have h3 : HasFDerivAt (score V sd sn) _ x := h1.add h2
  rw [h3.fderiv]; rfl

theorem d_score_norm (hs : ContDiff ℝ 1 sd) (hn : ContDiff ℝ 1 sn) {M : ℝ} (M0 : 0 ≤ M) (hM : ∀ x, ‖fderiv ℝ sd x‖ ≤ M)
    (hN : ∀ x, ‖fderiv ℝ sn x‖ ≤ M) (x : E) {u : E} (hu : ‖u‖ = 1) : ‖fderiv ℝ (score V sd sn) x u‖ ≤ M := by
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ M0)
  have h0 : ⟪fderiv ℝ (em sd) x u, fderiv ℝ (em sn) x u⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (dem_mem hs x u) (dem_mem hn x u)
  rw [d_score hs hn, norm_add_sq_real, h0]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (dem_norm hs hM x u) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (dem_norm hn hN x u) 2
  have h3 := V.norm_sq_eq_add_norm_sq_starProjection u
  rw [hu] at h3
  have h4 : M ^ 2 * (‖V.starProjection u‖ ^ 2 + ‖Vᗮ.starProjection u‖ ^ 2) = M ^ 2 := by rw [← h3]; ring
  linarith

/-- The derivative of the potential of a factor. -/
theorem d_pot {W : Submodule ℝ E} {L : W → ℝ} (hL : ContDiff ℝ 1 L) {s : W → W} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫)
    (c a : ℝ) (x u : E) : fderiv ℝ (fun x : E => c * (L (W.orthogonalProjectionOnto x) - a)) x u = -(c * ⟪u, em s x⟫) := by
  have h1 : HasFDerivAt (fun x : E => c * (L (W.orthogonalProjectionOnto x) - a))
      (c • (fderiv ℝ L (W.orthogonalProjectionOnto x)).comp (W.orthogonalProjectionOnto : E →L[ℝ] W)) x :=
    (((hL.differentiable one_ne_zero _).hasFDerivAt.comp x W.orthogonalProjectionOnto.hasFDerivAt).sub_const a).const_mul c
  rw [h1.fderiv]
  change c * fderiv ℝ L (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto u) = _
  rw [gr]
  have h2 : ⟪s (W.orthogonalProjectionOnto x), W.orthogonalProjectionOnto u⟫ = ⟪u, em s x⟫ := by
    change ⟪em s x, W.starProjection u⟫ = _
    rw [← symm_proj, W.starProjection_eq_self_iff.mpr (em_mem s x), real_inner_comm]
  rw [h2]; ring

end score

section functions
variable (V) (c τ r : ℝ) (Ld : V → ℝ) (sd : V → V) (xd : V) (Ln : Vᗮ → ℝ) (sn : Vᗮ → Vᗮ) (x₀ : Vᗮ)

/-- `q = (c / γ) u·s`. -/
noncomputable def fq (w : E × E) : ℝ := 1 / rate c τ r * (c * ⟪w.2, score V sd sn w.1⟫)

/-- `U`. -/
noncomputable def fU (w : E × E) : ℝ :=
  (Module.finrank ℝ V : ℝ) * qPn V c Ln x₀ w.1 + -1 * (c / rate c τ r * ⟪w.2, em sn w.1⟫) + qd Vᗮ w.2 * (1 +
    -(2 / (3 * (Module.finrank ℝ V : ℝ) - 7)) * ((fq V c τ r sd sn w + -1 * (c / rate c τ r * ⟪w.2, em sn w.1⟫)) *
      nuf (c / rate c τ r) (em sd) w.1))

/-- `Ψ`. -/
noncomputable def fΨ (w : E × E) : ℝ :=
  qPd V c Ld xd w.1 + qPn V c Ln x₀ w.1 + 1 / ((Module.finrank ℝ V : ℝ) - 1) * (-1 * fq V c τ r sd sn w +
    muf (c / rate c τ r) (score V sd sn) w.1 * (fq V c τ r sd sn w * fq V c τ r sd sn w) + 1 / 2 * qd Vᗮ w.2)

end functions

variable {Ld : V → ℝ} {sd : V → V} {xd : V} {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} {c τ r m M : ℝ}

theorem contDiff_score {n : WithTop ℕ∞} (hs : ContDiff ℝ n sd) (hn : ContDiff ℝ n sn) : ContDiff ℝ n (score V sd sn) :=
  (contDiff_em hs).add (contDiff_em hn)

theorem contDiff_fq (H : Model V Ld sd xd Ln sn x₀ c τ r m M) : ContDiff ℝ 3 (fq V c τ r sd sn) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_snd.inner ℝ ((contDiff_score H.sd3 H.sn3).comp contDiff_fst)))

theorem contDiff_pn (H : Model V Ld sd xd Ln sn x₀ c τ r m M) : ContDiff ℝ 3 (qPn V c Ln x₀) :=
  contDiff_const.mul ((H.Ln3.comp Vᗮ.orthogonalProjectionOnto.contDiff).sub contDiff_const)

theorem contDiff_pd (H : Model V Ld sd xd Ln sn x₀ c τ r m M) : ContDiff ℝ 3 (qPd V c Ld xd) :=
  contDiff_const.mul ((H.Ld3.comp V.orthogonalProjectionOnto.contDiff).sub contDiff_const)

theorem contDiff_fU (H : Model V Ld sd xd Ln sn x₀ c τ r m M) : ContDiff ℝ 3 (fU V c τ r sd Ln sn x₀) := by
  have h1 : ContDiff ℝ 3 fun w : E × E => -1 * (c / rate c τ r * ⟪w.2, em sn w.1⟫) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_snd.inner ℝ ((contDiff_em H.sn3).comp contDiff_fst)))
  have h2 : ContDiff ℝ 3 fun w : E × E => qd Vᗮ w.2 := contDiff_qd.comp contDiff_snd
  exact ((contDiff_const.mul ((contDiff_pn H).comp contDiff_fst)).add h1).add (h2.mul (contDiff_const.add
    (contDiff_const.mul (((contDiff_fq H).add h1).mul ((contDiff_nuf (contDiff_em H.sd3)).comp contDiff_fst)))))

theorem contDiff_fΨ (H : Model V Ld sd xd Ln sn x₀ c τ r m M) : ContDiff ℝ 3 (fΨ V c τ r Ld sd xd Ln sn x₀) := by
  have h2 : ContDiff ℝ 3 fun w : E × E => qd Vᗮ w.2 := contDiff_qd.comp contDiff_snd
  have q := contDiff_fq H
  exact (((contDiff_pd H).comp contDiff_fst).add ((contDiff_pn H).comp contDiff_fst)).add (contDiff_const.mul
    (((contDiff_const.mul q).add (((contDiff_muf (contDiff_score H.sd3 H.sn3)).comp contDiff_fst).mul (q.mul q))).add
      (contDiff_const.mul h2)))

section jets
variable (H : Model V Ld sd xd Ln sn x₀ c τ r m M) (z : Phase E)
include H

theorem frame : Fr V c τ r (score V sd sn) z (qSd V c τ r sd z.1 ^ 2) (qqd V c τ r sd (z.1, z.2)) (1 - qd Vᗮ (z.2 : E)) := by
  refine ⟨H.γ0, ?_, ?_, qd_add (norm_dir z.2)⟩
  · rw [symm_proj, ← idem_proj, ← symm_proj, proj_score, real_inner_self_eq_norm_sq, qSd]; ring
  · rw [symm_proj, proj_score, qqd]

theorem q_val : c / rate c τ r * ⟪(z.2 : E), score V sd sn z.1⟫ = qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2) := by
  rw [score_eq, inner_add_right, qqd, qqn]; ring

theorem jet_pn : K V c τ r (score V sd sn) z (fun w => qPn V c Ln x₀ w.1) (qPn V c Ln x₀ z.1) (-qqn V c τ r sn (z.1, z.2)) 0 0 :=
  (K.pos H.γ0 ((contDiff_pn H).of_le (by norm_num))).of_eq rfl (by
    have := d_pot (H.Ln3.of_le (by norm_num)) H.gn c (Ln x₀) z.1 (z.2 : E)
    change fderiv ℝ (fun x : E => c * (Ln (Vᗮ.orthogonalProjectionOnto x) - Ln x₀)) z.1 (z.2 : E) / _ = _
    rw [this, qqn]; ring) rfl rfl

theorem jet_pd : K V c τ r (score V sd sn) z (fun w => qPd V c Ld xd w.1) (qPd V c Ld xd z.1) (-qqd V c τ r sd (z.1, z.2)) 0 0 :=
  (K.pos H.γ0 ((contDiff_pd H).of_le (by norm_num))).of_eq rfl (by
    have := d_pot (H.Ld3.of_le (by norm_num)) H.gd c (Ld xd) z.1 (z.2 : E)
    change fderiv ℝ (fun x : E => c * (Ld (V.orthogonalProjectionOnto x) - Ld xd)) z.1 (z.2 : E) / _ = _
    rw [this, qqd]; ring) rfl rfl

theorem jet_qn : K V c τ r (score V sd sn) z (fun w => c / rate c τ r * ⟪w.2, em sn w.1⟫) (qqn V c τ r sn (z.1, z.2))
    (qhn V c τ r sn (z.1, z.2) + qSn V c τ r sn z.1 ^ 2 - (qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2) +
      ((Module.finrank ℝ V : ℝ) - 2 * (1 - qd Vᗮ (z.2 : E)))) * qqn V c τ r sn (z.1, z.2)) 0 (-qqn V c τ r sn (z.1, z.2)) := by
  refine (K.perp H.γ0 (contDiff_em (H.sn3.of_le (by norm_num))) (em_mem sn) (q_val H z) rfl
    (S2 := qSn V c τ r sn z.1 ^ 2) ?_).of_eq rfl ?_ rfl rfl
  · rw [score_eq, inner_add_left, inner_zero, zero_add, real_inner_self_eq_norm_sq, qSn]; ring
  · rw [qd_add (norm_dir z.2)]; rfl

theorem jet_q : K V c τ r (score V sd sn) z (fq V c τ r sd sn) (qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2))
    (qhd V c τ r sd (z.1, z.2) + qhn V c τ r sn (z.1, z.2) + (qSd V c τ r sd z.1 ^ 2 + qSn V c τ r sn z.1 ^ 2) -
      (qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2) + ((Module.finrank ℝ V : ℝ) - 2 * (1 - qd Vᗮ (z.2 : E)))) *
        (qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2)) - qqd V c τ r sd (z.1, z.2)) 1
    (-(qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2))) := by
  refine (K.score H.γ0 (contDiff_score (H.sd3.of_le (by norm_num)) (H.sn3.of_le (by norm_num))) (q_val H z)
    (frame H z).e2).of_eq rfl ?_ rfl rfl
  rw [qd_add (norm_dir z.2), d_score (H.sd3.of_le (by norm_num)) (H.sn3.of_le (by norm_num)), inner_add_right, norm_score, qhd, qhn, qSd, qSn]
  ring

theorem jet_b : K V c τ r (score V sd sn) z (fun w => qd Vᗮ w.2) (qd Vᗮ (z.2 : E))
    (2 * qqn V c τ r sn (z.1, z.2) - 2 * (qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2) +
      ((Module.finrank ℝ V : ℝ) - 3 * (1 - qd Vᗮ (z.2 : E)))) * qd Vᗮ (z.2 : E)) 0 (-(2 * qd Vᗮ (z.2 : E))) := by
  refine (K.wn H.γ0 (q_val H z) (qn := qqn V c τ r sn (z.1, z.2)) ?_ rfl).of_eq rfl ?_ rfl rfl
  · rw [perp_score]; rfl
  · rw [qd_add (norm_dir z.2)]

/-- The function `N` at the point. -/
theorem mu_val {R N : ℝ} (hR : R = √(1 + (qSd V c τ r sd z.1 ^ 2 + qSn V c τ r sn z.1 ^ 2))) (hN : N = 2 / 3 / (1 + R)) :
    muf (c / rate c τ r) (score V sd sn) z.1 = N / 2 := by
  rw [muf, norm_score, hN, hR, qSd, qSn]
  have : (c / rate c τ r) ^ 2 * (‖em sd z.1‖ ^ 2 + ‖em sn z.1‖ ^ 2) =
    (c / rate c τ r * ‖em sd z.1‖) ^ 2 + (c / rate c τ r * ‖em sn z.1‖) ^ 2 := by ring
  rw [this]; field_simp

/-- **The generator on the test function, from below.** -/
theorem lower {k Λ ε κ ν N R U e δ : ℝ} (hk : k = Module.finrank ℝ V) (hΛ : Λ = M / m) (hε : ε = qe c τ r M)
    (hκ : κ = 2 / (3 * k - 7)) (hν : ν = nuf (c / rate c τ r) (em sd) z.1)
    (hR : R = √(1 + (qSd V c τ r sd z.1 ^ 2 + qSn V c τ r sn z.1 ^ 2))) (hN : N = 2 / 3 / (1 + R))
    (hU : U = uu k κ (qd Vᗮ (z.2 : E)) (qqd V c τ r sd (z.1, z.2)) (qqn V c τ r sn (z.1, z.2)) (qPn V c Ln x₀ z.1) ν)
    (he : e = eta k Λ ε * Real.exp (1 / 48 * psi k (qd Vᗮ (z.2 : E)) (qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2)) N
      (qPd V c Ld xd z.1 + qPn V c Ln x₀ z.1))) (δ0 : 0 < δ) :
    fU V c τ r sd Ln sn x₀ (z.1, z.2) = U ∧ fΨ V c τ r Ld sd xd Ln sn x₀ (z.1, z.2) = psi k (qd Vᗮ (z.2 : E))
        (qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2)) N (qPd V c Ld xd z.1 + qPn V c Ln x₀ z.1) ∧
      (k * qPn V c Ln x₀ z.1 + qd Vᗮ (z.2 : E)) / 4 ≤ U ∧
      rate c τ r * (((1 + (U + δ) ^ (ε ^ 2 / 360) * (1 + e)) ^ 2)⁻¹ * ((U + δ) ^ (ε ^ 2 / 360 - 1) *
        ((1 + e) * (ε ^ 2 / 360 * (ε ^ 2 / (8 * (k * Λ ^ 2))) / 2 * U - δ)))) ≤
      gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection)
        (tst (ε ^ 2 / 360) δ (eta k Λ ε) (fU V c τ r sd Ln sn x₀) (fΨ V c τ r Ld sd xd Ln sn x₀)) (up z) := by
  have γ0 := H.γ0
  have c0 := H.c0
  have M0 : 0 < M := H.m0.trans_le H.mM
  have F := frame H z
  have h := H.pt z
  rw [← hk, ← hΛ, ← hε] at h
  have k3 := h.hk
  have κ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by norm_num) (by linarith)
  have κ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith)]; linarith
  have hκ' : κ * (3 * k - 7) = 2 := by rw [hκ]; exact div_mul_cancel₀ _ (by linarith)
  obtain ⟨ν0, ν1⟩ := nuf_facts (c / rate c τ r) (em sd) z.1
  rw [← hν] at ν0 ν1
  have ν2 : ν ^ 2 * (1 + 4 * qSd V c τ r sd z.1 ^ 2) = 1 := by rw [qSd, mul_pow]; exact ν1
  have hu : ‖(z.2 : E)‖ = 1 := norm_dir z.2
  have a0 : 0 ≤ c / rate c τ r := by positivity
  have e2 : c / rate c τ r * M = ε ^ 2 * rate c τ r := by rw [hε, H.qe_sq]; field_simp
  -- the two derivatives along the flow
  have l1 : |qqd V c τ r sd (z.1, z.2) * (fderiv ℝ (nuf (c / rate c τ r) (em sd)) z.1 (z.2 : E) / rate c τ r)| ≤ ε ^ 2 := by
    have h1 := nu_small (contDiff_em (H.sd3.of_le (by norm_num))) a0 (x := z.1) (u := (z.2 : E)) (D := ε ^ 2 * rate c τ r)
      (p := qqd V c τ r sd (z.1, z.2)) (by
        rw [← e2]
        refine mul_le_mul_of_nonneg_left ((dem_norm (H.sd3.of_le (by norm_num)) H.Md _ _).trans ?_) a0
        have h2 : ‖V.starProjection (z.2 : E)‖ ≤ 1 := (V.norm_starProjection_apply_le _).trans hu.le
        nlinarith) h.qd_le
    rw [← mul_div_assoc, abs_div, abs_of_pos γ0, div_le_iff₀ γ0]; exact h1
  have l2 : |(qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2)) ^ 2 *
      (fderiv ℝ (muf (c / rate c τ r) (score V sd sn)) z.1 (z.2 : E) / rate c τ r)| ≤ ε ^ 2 / 3 := by
    have h1 := mu_small (contDiff_score (H.sd3.of_le (by norm_num)) (H.sn3.of_le (by norm_num))) a0 (x := z.1) (u := (z.2 : E))
      (D := ε ^ 2 * rate c τ r) (p := qqd V c τ r sd (z.1, z.2) + qqn V c τ r sn (z.1, z.2)) (by
        rw [← e2]
        exact mul_le_mul_of_nonneg_left (d_score_norm (H.sd3.of_le (by norm_num)) (H.sn3.of_le (by norm_num)) M0.le H.Md H.Mn _ hu) a0)
      (by
        refine abs_le_of_sq_le_sq (h.q_le.trans (le_of_eq ?_)) (by positivity)
        rw [mul_pow, norm_score, qSd, qSn]; ring)
    rw [← mul_div_assoc, abs_div, abs_of_pos γ0, div_le_iff₀ γ0]; linarith
  -- the functions
  have kU := K_U F (jet_pn H z) (hk ▸ jet_qn H z) (hk ▸ jet_q H z) (hk ▸ jet_b H z)
    ((K.pos γ0 (contDiff_nuf (a := c / rate c τ r) (contDiff_em (H.sd3.of_le (by norm_num))))).of_eq hν.symm rfl rfl rfl) hκ'
  obtain ⟨S, hS⟩ : ∃ S, S = √(qSd V c τ r sd z.1 ^ 2 + qSn V c τ r sn z.1 ^ 2) := ⟨_, rfl⟩
  have S2 : S ^ 2 = qSd V c τ r sd z.1 ^ 2 + qSn V c τ r sn z.1 ^ 2 := by rw [hS]; exact Real.sq_sqrt (by positivity)
  have R2 : R ^ 2 = 1 + S ^ 2 := by rw [hR, Real.sq_sqrt (by positivity), S2]
  have R0 : 0 ≤ R := by rw [hR]; exact Real.sqrt_nonneg _
  have kΨ := K_Ψ F (jet_pd H z) (jet_pn H z) (hk ▸ jet_q H z) (hk ▸ jet_b H z)
    ((K.pos γ0 (contDiff_muf (a := c / rate c τ r) (contDiff_score (H.sd3.of_le (by norm_num)) (H.sn3.of_le (by norm_num))))).of_eq
      (mu_val H z hR hN) rfl rfl rfl) (by linarith : k - 1 ≠ 0) S2
  have eU : fU V c τ r sd Ln sn x₀ = fun w => k * qPn V c Ln x₀ w.1 + -1 * (c / rate c τ r * ⟪w.2, em sn w.1⟫) + qd Vᗮ w.2 * (1 +
      -κ * ((fq V c τ r sd sn w + -1 * (c / rate c τ r * ⟪w.2, em sn w.1⟫)) * nuf (c / rate c τ r) (em sd) w.1)) := by
    funext w; rw [fU, hκ, hk]
  have eΨ : fΨ V c τ r Ld sd xd Ln sn x₀ = fun w => qPd V c Ld xd w.1 + qPn V c Ln x₀ w.1 + 1 / (k - 1) * (-1 * fq V c τ r sd sn w +
      muf (c / rate c τ r) (score V sd sn) w.1 * (fq V c τ r sd sn w * fq V c τ r sd sn w) + 1 / 2 * qd Vᗮ w.2) := by
    funext w; rw [fΨ, hk]
  rw [← eU, ← hU] at kU
  rw [← eΨ] at kΨ
  have low := h.low κ0 κ1 ν0 ν2
  have U0 : 0 ≤ U := by
    rw [hU]; refine le_trans ?_ low
    have := h.pn0; have := h.b0
    positivity
  refine ⟨kU.val, kΨ.val, by rw [hU]; exact low, ?_⟩
  have Y := main h κ0 κ1 ν0 ν2 l1 (by rw [hS]; exact Real.sqrt_nonneg _) S2 R0 R2
    (by rw [hN]; field_simp : N * (1 + R) = 2 / 3) l2 δ0 he
  have η0 : 0 < eta k Λ ε := by
    have := h.ε0; have := h.y3
    have : 0 < k - 1 := by linarith
    rw [eta]; positivity
  rw [← hU] at Y
  refine le_trans (le_of_eq ?_) (test_gen F (sq_nonneg _) (sub_nonneg.mpr h.b1) h.cd δ0 η0 kU kΨ U0 he Y)
  ring

end jets

end RTS.RankStrongModel
