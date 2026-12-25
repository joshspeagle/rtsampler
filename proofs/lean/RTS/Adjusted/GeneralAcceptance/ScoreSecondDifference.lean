import RTS.Adjusted.GeneralAcceptance.KickDerivative
import RTS.Adjusted.GeneralAcceptance.MidpointKeyEstimate

/-!
# The second difference of the score at a midpoint (paper: `thm:acceptance`)

Let `y` be the midpoint of a step, `u` the direction after half of the kick, and `v₊ = kick δ e u`, `v₋ = kick δ e (-u)` the directions of the two
halves of the step. The gradient of the energy error on the sphere of directions contains the sum `(s (y + r v₊) - s y) + (s (y + r v₋) - s y)`.
Because `v₊` is close to `u` and `v₋` is close to `-u`, this is a second difference of the score.

* `second_diff`: it is at most `r ∫₀¹ |B_θ(u) u| dθ + r M (|v₊ - u| + |v₋ + u|)`, where `B_θ(u) = Ds (y + θ r v₊) - Ds (y + θ r v₋)`. The vector
  `B_θ(u) u` is `bt s r y e δ θ u`.
* `bt_mean`: for a fixed `θ` the key estimate `AccPointKey.key` gives `d ∫ |B_θ(u) u|² du ≤ θ² ((2 κ + 2) r N)²`, where `κ ≥ e^{|δ|}` bounds the
  derivative of the kick.
* `seg_mean`: the same for the mean over `θ`, `d ∫ (∫₀¹ |B_θ(u) u| dθ)² du ≤ ((2 κ + 2) r N)² / 3`.
-/

open MeasureTheory Measure Real Set
open scoped RealInnerProductSpace

namespace RTS.AccPointSeg

open Sampler AccDefs AccKick AccPointKey

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M N : ℝ}

/-- The derivative of the score is bounded by `M`. -/
theorem norm_ds (T : Smo U s M N) (x z : E) : ‖fderiv ℝ s x z‖ ≤ M * ‖z‖ := by
  have h : ‖fderiv ℝ s x‖ ≤ M := norm_fderiv_le_of_lip' ℝ T.M0.le (.of_forall fun y => T.lip y x)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The difference of the scores at the two ends of a segment as an integral. -/
theorem second_diff (T : Smo U s M N) {r : ℝ} (r0 : 0 ≤ r) (y a b u : E) :
    ‖(s (y + r • a) - s y) + (s (y + r • b) - s y)‖ ≤
      r * (∫ θ in (0 : ℝ)..1, ‖(fderiv ℝ s (y + (θ * r) • a) - fderiv ℝ s (y + (θ * r) • b)) u‖) + r * (M * (‖a - u‖ + ‖b + u‖)) := by
  have cH : Continuous (fderiv ℝ s) := T.C1.continuous_fderiv one_ne_zero
  have l : ∀ (a : E) (θ : ℝ), HasDerivAt (fun θ : ℝ => s (y + (θ * r) • a)) (fderiv ℝ s (y + (θ * r) • a) (r • a)) θ := fun a θ => by
    have h : HasDerivAt (fun θ : ℝ => y + (θ * r) • a) (r • a) θ := by
      simpa using (((hasDerivAt_id θ).mul_const r).smul_const a).const_add y
    exact ((T.C1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ h
  have c : ∀ a b : E, Continuous fun θ : ℝ => fderiv ℝ s (y + (θ * r) • a) b := fun a b => (cH.comp (by fun_prop)).clm_apply continuous_const
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun θ _ => (l a θ).add (l b θ)) (((c a _).add (c b _)).intervalIntegrable _ _)
  simp only [one_mul, zero_mul, zero_smul, add_zero, Pi.add_apply] at f
  have e : (s (y + r • a) - s y) + (s (y + r • b) - s y) = s (y + r • a) + s (y + r • b) - (s y + s y) := by abel
  have cg : Continuous fun θ : ℝ => ‖(fderiv ℝ s (y + (θ * r) • a) - fderiv ℝ s (y + (θ * r) • b)) u‖ := by
    simp only [_root_.sub_apply]; exact ((c a u).sub (c b u)).norm
  rw [e, ← f]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (g := fun θ => r * ‖(fderiv ℝ s (y + (θ * r) • a) - fderiv ℝ s (y + (θ * r) • b)) u‖ +
    r * (M * (‖a - u‖ + ‖b + u‖))) (.of_forall fun θ _ => ?_) (((cg.const_mul r).add continuous_const).intervalIntegrable _ _)).trans_eq ?_
  · have e1 : fderiv ℝ s (y + (θ * r) • a) (r • a) + fderiv ℝ s (y + (θ * r) • b) (r • b) =
        r • ((fderiv ℝ s (y + (θ * r) • a) - fderiv ℝ s (y + (θ * r) • b)) u + (fderiv ℝ s (y + (θ * r) • a) (a - u) + fderiv ℝ s (y + (θ * r) • b) (b + u))) := by
      simp only [_root_.sub_apply, map_sub, map_add, map_smul]; module
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg r0, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))) r0
    rw [mul_add]; exact add_le_add (norm_ds T _ _) (norm_ds T _ _)
  · rw [intervalIntegral.integral_add ((cg.const_mul r).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    simp

/-! ### The matrix term along the segment -/

/-- The vector `B_θ(u) u`, where `B_θ(u) = Ds (y + θ r v₊) - Ds (y + θ r v₋)` is the difference of the derivatives of the score at two points on the
two halves of the step. -/
noncomputable def bt (s : E → E) (r : ℝ) (y e : E) (δ θ : ℝ) (u : E) : E :=
  (fderiv ℝ s (y + (θ * r) • kick δ e u) - fderiv ℝ s (y + (θ * r) • kick δ e (-u))) u

variable {e : E} {δ r : ℝ} {y : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kick_cont (he : ‖e‖ = 1) (δ : ℝ) : Continuous (fun u : Dir E => kick δ e u) ∧ Continuous fun u : Dir E => kick δ e (-u) :=
  ⟨AccSphere.cont_dir fun u => (KickMore.contDiffAt_kick δ he (norm_dir u) (k := 1)).continuousAt,
    AccSphere.cont_dir (f := fun u => kick δ e (-u)) fun u => (contDiffAt_kick_neg δ he (norm_dir u) (k := 1)).continuousAt⟩

theorem bt_cont (T : Smo U s M N) (he : ‖e‖ = 1) : Continuous fun p : ℝ × Dir E => bt s r y e δ p.1 p.2 := by
  have cH : Continuous (fderiv ℝ s) := T.C1.continuous_fderiv one_ne_zero
  obtain ⟨c1, c2⟩ := kick_cont he δ
  have g : ∀ {k : Dir E → E}, Continuous k → Continuous fun p : ℝ × Dir E => fderiv ℝ s (y + (p.1 * r) • k p.2) := fun ck =>
    cH.comp (continuous_const.add ((continuous_fst.mul continuous_const).smul (ck.comp continuous_snd)))
  exact ((g c1).sub (g c2)).clm_apply (continuous_subtypeVal.comp continuous_snd)

theorem bt_le (T : Smo U s M N) (θ : ℝ) (u : Dir E) : ‖bt s r y e δ θ u‖ ≤ 2 * M := by
  rw [bt, _root_.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_ds T _ _) (norm_ds T _ _)).trans_eq ?_)
  rw [norm_dir]; ring

/-- The key estimate for the matrix `B_θ`. -/
theorem bt_mean [Nontrivial E] (T : Smo U s M N) (he : ‖e‖ = 1) (r0 : 0 ≤ r) {κ : ℝ} (hκ : exp |δ| ≤ κ) {θ : ℝ} (θ0 : 0 ≤ θ) :
    cod E * ∫ u : Dir E, ‖bt s r y e δ θ u‖ ^ 2 ∂unif E ≤ θ ^ 2 * ((2 * κ + 2) * r * N) ^ 2 := by
  have κ0 : 0 ≤ κ := (exp_pos _).le.trans hκ
  have ρ0 : 0 ≤ θ * r := mul_nonneg θ0 r0
  have c1 : ∀ u : Dir E, ContDiffAt ℝ 1 (kick δ e) u := fun u => KickMore.contDiffAt_kick δ he (norm_dir u)
  have c2 : ∀ u : Dir E, ContDiffAt ℝ 1 (fun u => kick δ e (-u)) u := fun u => contDiffAt_kick_neg δ he (norm_dir u)
  have d : ∀ {k : E → E} {u : E}, ContDiffAt ℝ 1 k u → ∀ v, fderiv ℝ (fun u => y + (θ * r) • k u) u v = (θ * r) • fderiv ℝ k u v := fun {k u} hk v => by
    have h : HasFDerivAt (fun u => y + (θ * r) • k u) ((θ * r) • fderiv ℝ k u) u :=
      ((hk.differentiableAt one_ne_zero).hasFDerivAt.const_smul (θ * r)).const_add y
    rw [h.fderiv]; rfl
  have h := key T (p := fun u => y + (θ * r) • kick δ e u) (q := fun u => y + (θ * r) • kick δ e (-u)) (l := θ * r * κ) (m := θ * r)
    (fun u => contDiffAt_const.add (contDiffAt_const.smul (c1 u))) (fun u => contDiffAt_const.add (contDiffAt_const.smul (c2 u)))
    (by positivity) ρ0 (fun u v hv => ?_) (fun u v hv => ?_) fun u => ?_
  · refine h.trans_eq ?_; ring
  · rw [d (c1 u), fderiv_kick δ he (norm_dir u), norm_smul, Real.norm_eq_abs, abs_of_nonneg ρ0, mul_assoc (θ * r)]
    exact mul_le_mul_of_nonneg_left ((norm_dkick_le δ he (norm_dir u) hv).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))) ρ0
  · rw [d (c2 u), fderiv_kick_neg δ he (norm_dir u), norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg ρ0, mul_assoc (θ * r)]
    refine mul_le_mul_of_nonneg_left ((norm_dkick_le (-δ) he (norm_dir u) hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) ρ0
    rwa [abs_neg]
  · have k1 := norm_kick δ he (norm_dir u)
    have k2 := norm_kick δ he (u := -(u : E)) (by rw [norm_neg]; exact norm_dir u)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ρ0, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by rw [k1, k2]; norm_num)) ρ0

/-- The mean over `θ` of functions `F θ` on the sphere whose mean squares are at most `θ² A / c`. -/
theorem mean_seg [Nontrivial E] {F : ℝ → Dir E → ℝ} (cF : Continuous fun p : ℝ × Dir E => F p.1 p.2) {B : ℝ} (hB : ∀ θ u, |F θ u| ≤ B) {c A : ℝ}
    (c0 : 0 ≤ c) (hA : ∀ θ ∈ Icc (0 : ℝ) 1, c * ∫ u, F θ u ^ 2 ∂unif E ≤ θ ^ 2 * A) :
    (Continuous fun u : Dir E => ∫ θ in (0 : ℝ)..1, F θ u) ∧ c * ∫ u : Dir E, (∫ θ in (0 : ℝ)..1, F θ u) ^ 2 ∂unif E ≤ A / 3 := by
  have c' : Continuous fun p : Dir E × ℝ => F p.2 p.1 := cF.comp (continuous_snd.prodMk continuous_fst)
  have cF2 : Continuous fun p : ℝ × Dir E => F p.1 p.2 ^ 2 := cF.pow 2
  have c'2 : Continuous fun p : Dir E × ℝ => F p.2 p.1 ^ 2 := c'.pow 2
  have c1 : Continuous fun u : Dir E => ∫ θ in (0 : ℝ)..1, F θ u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (u : Dir E) (θ : ℝ) => F θ u) c' _ _
  have c2 : Continuous fun u : Dir E => ∫ θ in (0 : ℝ)..1, F θ u ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (u : Dir E) (θ : ℝ) => F θ u ^ 2) c'2 _ _
  refine ⟨c1, ?_⟩
  have B2 : ∀ θ u, ‖F θ u ^ 2‖ ≤ B ^ 2 := fun θ u => by
    rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB θ u) 2
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) := ⟨by simp⟩
  -- Jensen's inequality for the mean over `θ`
  have j : ∀ u : Dir E, (∫ θ in (0 : ℝ)..1, F θ u) ^ 2 ≤ ∫ θ in (0 : ℝ)..1, F θ u ^ 2 := fun u => by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact sq_mean_le (MemLp.of_bound (cF.comp (Continuous.prodMk_left u)).aestronglyMeasurable B (.of_forall fun θ => hB θ u))
  have I : Integrable (Function.uncurry fun (θ : ℝ) (u : Dir E) => F θ u ^ 2) (((volume : Measure ℝ).restrict (uIoc 0 1)).prod (unif E)) := by
    rw [uIoc_of_le zero_le_one]
    exact Integrable.of_bound cF2.aestronglyMeasurable (B ^ 2) (.of_forall fun p => B2 p.1 p.2)
  have c3 : Continuous fun θ : ℝ => ∫ u : Dir E, F θ u ^ 2 ∂unif E :=
    continuous_of_dominated (fun θ => (cF2.comp (Continuous.prodMk_right θ)).aestronglyMeasurable) (bound := fun _ => B ^ 2)
      (fun θ => .of_forall fun u => B2 θ u) (integrable_const _) (.of_forall fun u => cF2.comp (Continuous.prodMk_left u))
  calc c * ∫ u : Dir E, (∫ θ in (0 : ℝ)..1, F θ u) ^ 2 ∂unif E
      ≤ c * ∫ u : Dir E, (∫ θ in (0 : ℝ)..1, F θ u ^ 2) ∂unif E :=
        mul_le_mul_of_nonneg_left (integral_mono (AccSphere.int_dir (c1.pow 2)) (AccSphere.int_dir c2) j) c0
    _ = ∫ θ in (0 : ℝ)..1, c * ∫ u : Dir E, F θ u ^ 2 ∂unif E := by
        rw [← intervalIntegral_integral_swap I, intervalIntegral.integral_const_mul]
    _ ≤ ∫ θ in (0 : ℝ)..1, θ ^ 2 * A :=
        intervalIntegral.integral_mono_on zero_le_one ((c3.const_mul _).intervalIntegrable _ _)
          (((continuous_pow 2).mul continuous_const).intervalIntegrable _ _) hA
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring

/-- **The matrix term of the second difference has a mean square of order `(r N)²/d`** on the sphere of directions. -/
theorem seg_mean [Nontrivial E] (T : Smo U s M N) (he : ‖e‖ = 1) (r0 : 0 ≤ r) {κ : ℝ} (hκ : exp |δ| ≤ κ) :
    (Continuous fun u : Dir E => ∫ θ in (0 : ℝ)..1, ‖bt s r y e δ θ u‖) ∧
    cod E * ∫ u : Dir E, (∫ θ in (0 : ℝ)..1, ‖bt s r y e δ θ u‖) ^ 2 ∂unif E ≤ ((2 * κ + 2) * r * N) ^ 2 / 3 :=
  mean_seg (bt_cont T he).norm (B := 2 * M) (fun θ u => by rw [abs_norm]; exact bt_le T θ u) (Nat.cast_nonneg _)
    fun _ hθ => bt_mean T he r0 hκ hθ.1

end RTS.AccPointSeg
