import RTS.Bias.Shadow.ModifiedDensity

/-!
# Shadow density: the statements of the paper (paper: `thm:shadow`, `prop:palindromic`)

`scr L = -∇L`, `Hess L = ∇²L`, `F = c s` with `c = 1/(D-1)`. The step of a scheme `l` with step size `h` is
`st F (l.map (scale h))`, and `DKD h`, `KDK h` are the two schemes of the paper (`DKD_scale`, `KDK_scale`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
open RTS.ShadowTaylor RTS.ShadowWord RTS.ShadowDensity RTS.ShadowSmooth RTS.ShadowMain RTS.Sampler RTS.FlowSteps
open RTS.KdkGeneral

namespace RTS.ShadowThm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The score `s = -∇L`. -/
noncomputable def scr (L : E → ℝ) (x : E) : E := -(gradient L x)

/-- The Hessian of `L`. -/
noncomputable def Hess (L : E → ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (gradient L) x

theorem cod_ne (hD : 2 ≤ Module.finrank ℝ E) : (cod E : ℝ) ≠ 0 := by
  have : 1 ≤ cod E := by unfold cod; omega
  positivity

variable {L : E → ℝ}

theorem hess_eq : (fun x => -(fderiv ℝ (scr L) x)) = Hess L := by
  funext x
  have : fderiv ℝ (scr L) x = -(fderiv ℝ (gradient L) x) := fderiv_fun_neg
  rw [this, neg_neg]; rfl

theorem tgt (hL : ContDiff ℝ 6 L) : Tgt L (scr L) := Tgt.of_contDiff (hL.of_le (by norm_num))

/-- The defect of `ρ_h = e^{-h² φ} ρ₀` for a step of the scheme `l`, `φ = α uᵀHu + β c |P_u s|²`. -/
noncomputable def shadowDefect (L : E → ℝ) (α β : ℝ) (l : List Sub) (h : ℝ) (z : Phase E) : ℝ :=
  defect (dens L (phiW α β (Hess L) (scr L)) h) (fld (scr L)) l z

theorem shadowDefect_eq (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) (α β t : ℝ) (l : List Sub) (z : Phase E) :
    shadowDefect L α β (l.map (scale t)) t z = (pr (tgt hL) (cod_ne hD)).dfc α β l t z := by
  rw [shadowDefect, ← hess_eq, defect_eq (tgt hL) (cod_ne hD)]

/-- `prop:palindromic`: let `L ∈ C⁶` and `D ≥ 2`. For a palindromic composition `l` of drifts and exact kicks whose
drift arcs and kick arcs have the sum `1`, the density `e^{-h² φ} ρ₀` with
`φ = α₂ uᵀHu + β₂ c |P_u s|²`, `α₂ = ½ ∑ p_e² b_e - 1/6`, `β₂ = ½ ∑ r_j² a_j - 1/6` has a one-step defect
bounded by `C |h|⁵` on every compact set. Here `p_e` is the drift arc before the kick `b_e` and `r_j` the kick
arc before the drift `a_j`. -/
theorem shadow_word (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l)
    (hd : dsum l = 1) (hk : ksum l = 1) {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ z ∈ U,
      |shadowDefect L (alpha l) (beta l) (l.map (scale h)) h z| ≤ C * |h| ^ 5 := by
  have hs : ContDiff ℝ 5 (scr L) := contDiff_score hL (by norm_num)
  obtain ⟨C, hC, hb⟩ := shadow_bound (pr (tgt hL) (cod_ne hD)) hl ((path_sums l).1.trans hd) ((path_sums l).2.trans hk)
    (fun K hK => exp_dfc (tgt hL) (cod_ne hD) (n := 3) (hL.of_le (by norm_num)) hs _ _ l hK) hU
  refine ⟨C, hC, fun h hh z hz => ?_⟩
  rw [shadowDefect_eq hL hD]
  exact hb z hz h hh

/-- `prop:palindromic`, part (ii) of `thm:shadow` for every palindromic composition: as long as a trajectory of
`K` steps stays in `U`, its energy error is `-h² [φ(z_K) - φ(z₀)] + r` with `|r| ≤ C K |h| h⁴`. -/
theorem trajectory_word [MeasurableSpace E] [BorelSpace E] (hL : ContDiff ℝ 6 L)
    (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1)
    {U : Set (Phase E)} (hU : IsCompact U) : ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ (K : ℕ) (z : Phase E),
      (∀ k < K, (st (fld (scr L)) (l.map (scale h)))^[k] z ∈ U) →
      |energy L (fun _ : Unit => fld (scr L)) (moves (l.map (scale h)) fun _ : Fin K => ()) z -
        -h ^ 2 * (phiW (alpha l) (beta l) (Hess L) (scr L) ((st (fld (scr L)) (l.map (scale h)))^[K] z) -
          phiW (alpha l) (beta l) (Hess L) (scr L) z)| ≤ C * (K * |h|) * h ^ 4 := by
  obtain ⟨C, hC, hb⟩ := shadow_word hL hD hl hd hk hU
  refine ⟨C, hC, fun h hh K z hz => ?_⟩
  set Φ := st (fld (scr L)) (l.map (scale h)) with hΦ
  set φ := phiW (alpha l) (beta l) (Hess L) (scr L) with hφ
  rw [energy_sum]
  have e : ∀ y : Phase E, L (Φ y).1 - L y.1 + cod E * lt (fld (scr L)) (l.map (scale h)) y =
      shadowDefect L (alpha l) (beta l) (l.map (scale h)) h y - h ^ 2 * (φ (Φ y) - φ y) := fun y => by
    have h1 := run_eq (tgt hL) (cod_ne hD) h l y
    have h2 := phi_eq (tgt hL) (cod_ne hD) (alpha l) (beta l)
    rw [hess_eq] at h2
    rw [shadowDefect_eq hL hD, Pair.dfc, h1.1, h1.2, h2]; ring
  have tel : ∑ k ∈ Finset.range K, (φ (Φ (Φ^[k] z)) - φ (Φ^[k] z)) = φ (Φ^[K] z) - φ z := by
    have := Finset.sum_range_sub (fun k => φ (Φ^[k] z)) K
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id] using this
  have e2 : ∑ k ∈ Finset.range K, (L (Φ (Φ^[k] z)).1 - L (Φ^[k] z).1 +
      cod E * lt (fld (scr L)) (l.map (scale h)) (Φ^[k] z)) - -h ^ 2 * (φ (Φ^[K] z) - φ z) =
      ∑ k ∈ Finset.range K, shadowDefect L (alpha l) (beta l) (l.map (scale h)) h (Φ^[k] z) := by
    rw [Finset.sum_congr rfl fun k _ => e (Φ^[k] z), Finset.sum_sub_distrib, ← Finset.mul_sum, tel]; ring
  rw [e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k ∈ Finset.range K, C * |h| ^ 5 :=
        Finset.sum_le_sum fun k hk => hb h hh _ (hz k (Finset.mem_range.mp hk))
    _ = C * (K * |h|) * h ^ 4 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : h ^ 4 = |h| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [this]; ring

/-! ### The two schemes -/

theorem phiD_eq (z : Phase E) : phiW (-(1 / 24)) (1 / 12) (Hess L) (scr L) z =
    phiD (Hess L) (scr L) (cod E : ℝ)⁻¹ z.1 z.2 := by rw [phiW, phiD]; ring

theorem phiK_eq (z : Phase E) : phiW (1 / 12) (-(1 / 24)) (Hess L) (scr L) z =
    phiK (Hess L) (scr L) (cod E : ℝ)⁻¹ z.1 z.2 := by rw [phiW, phiK]; ring

/-- `thm:shadow`(i), DKD. -/
theorem shadow_DKD (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ z ∈ U,
      |defect (dens L (fun z => phiD (Hess L) (scr L) (cod E : ℝ)⁻¹ z.1 z.2) h) (fld (scr L)) (DKD h) z| ≤
        C * |h| ^ 5 := by
  obtain ⟨C, hC, hb⟩ := shadow_word hL hD (l := DKD 1) rfl DKD_sums.1 DKD_sums.2 hU
  refine ⟨C, hC, fun h hh z hz => ?_⟩
  have := hb h hh z hz
  rw [shadowDefect, const_DKD.1, const_DKD.2, funext (phiD_eq (L := L)), ← DKD_scale] at this
  exact this

/-- `thm:shadow`(i), KDK. -/
theorem shadow_KDK (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E) {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ z ∈ U,
      |defect (dens L (fun z => phiK (Hess L) (scr L) (cod E : ℝ)⁻¹ z.1 z.2) h) (fld (scr L)) (KDK h) z| ≤
        C * |h| ^ 5 := by
  obtain ⟨C, hC, hb⟩ := shadow_word hL hD (l := KDK 1) rfl KDK_sums.1 KDK_sums.2 hU
  refine ⟨C, hC, fun h hh z hz => ?_⟩
  have := hb h hh z hz
  rw [shadowDefect, const_KDK.1, const_KDK.2, funext (phiK_eq (L := L)), ← KDK_scale] at this
  exact this

/-- `thm:shadow`(ii), DKD: the energy error `eq:W` of a trajectory of `K` steps that stays in `U` is
`-h² [φ(z_K) - φ(z₀)] + r` with `|r| ≤ C S h⁴`, `S = K |h|`. -/
theorem trajectory_DKD [MeasurableSpace E] [BorelSpace E] (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E)
    {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ (K : ℕ) (z : Phase E), (∀ k < K, (st (fld (scr L)) (DKD h))^[k] z ∈ U) →
      |energy L (fun _ : Unit => fld (scr L)) (moves (DKD h) fun _ : Fin K => ()) z -
        -h ^ 2 * (phiD (Hess L) (scr L) (cod E : ℝ)⁻¹ ((st (fld (scr L)) (DKD h))^[K] z).1
          ((st (fld (scr L)) (DKD h))^[K] z).2 - phiD (Hess L) (scr L) (cod E : ℝ)⁻¹ z.1 z.2)| ≤
        C * (K * |h|) * h ^ 4 := by
  obtain ⟨C, hC, hb⟩ := trajectory_word hL hD (l := DKD 1) rfl DKD_sums.1 DKD_sums.2 hU
  refine ⟨C, hC, fun h hh K z hz => ?_⟩
  rw [DKD_scale] at hz ⊢
  have := hb h hh K z hz
  rwa [const_DKD.1, const_DKD.2, phiD_eq, phiD_eq] at this

/-- `thm:shadow`(ii), KDK. -/
theorem trajectory_KDK [MeasurableSpace E] [BorelSpace E] (hL : ContDiff ℝ 6 L) (hD : 2 ≤ Module.finrank ℝ E)
    {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ (K : ℕ) (z : Phase E), (∀ k < K, (st (fld (scr L)) (KDK h))^[k] z ∈ U) →
      |energy L (fun _ : Unit => fld (scr L)) (moves (KDK h) fun _ : Fin K => ()) z -
        -h ^ 2 * (phiK (Hess L) (scr L) (cod E : ℝ)⁻¹ ((st (fld (scr L)) (KDK h))^[K] z).1
          ((st (fld (scr L)) (KDK h))^[K] z).2 - phiK (Hess L) (scr L) (cod E : ℝ)⁻¹ z.1 z.2)| ≤
        C * (K * |h|) * h ^ 4 := by
  obtain ⟨C, hC, hb⟩ := trajectory_word hL hD (l := KDK 1) rfl KDK_sums.1 KDK_sums.2 hU
  refine ⟨C, hC, fun h hh K z hz => ?_⟩
  rw [KDK_scale] at hz ⊢
  have := hb h hh K z hz
  rwa [const_KDK.1, const_KDK.2, phiK_eq, phiK_eq] at this

end RTS.ShadowThm
