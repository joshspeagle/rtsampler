import Mathlib

/-!
# Smooth integrals and smooth limits (paper: `lem:poisson`)

* `measurable_iteratedFDeriv`, `smooth_integral`: derivatives of all orders under an integral.
* `landau`: a derivative is small when the function is small and the second derivative is bounded.
* `smooth_limit`: a locally uniformly convergent sequence with locally bounded derivatives of all
  orders has a smooth limit, and all derivatives converge.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace RTS.SmoothTools

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

section integral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem stronglyMeasurable_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Ω → Z → G} (hF : ∀ w, StronglyMeasurable fun o => F o w) (hd : ∀ o, Differentiable ℝ (F o))
    (w : Z) : StronglyMeasurable fun o => fderiv ℝ (F o) w := by
  let b := Module.finBasis ℝ Z
  have h1 : ∀ v : Z, StronglyMeasurable fun o => fderiv ℝ (F o) w v := by
    intro v
    refine stronglyMeasurable_of_tendsto (u := atTop)
      (f := fun (n : ℕ) o => ((n : ℝ) + 1) • (F o (w + ((n : ℝ) + 1)⁻¹ • v) - F o w))
      (fun n => ((hF _).sub (hF _)).const_smul _) ?_
    rw [tendsto_pi_nhds]
    intro o
    have h := ((hd o w).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    have t : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => by
        have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact inv_pos.mpr this⟩
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := h.comp t
    simpa [Function.comp_def] using this
  have h2 : ∀ L : Z →L[ℝ] G, L = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
      (L (b i)) := by
    intro L
    ext v
    conv_lhs => rw [← b.sum_repr v, map_sum]
    have := map_sum (ContinuousLinearMap.apply ℝ G v) (fun i =>
      (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (L (b i))) Finset.univ
    simp only [ContinuousLinearMap.apply_apply] at this
    rw [this]; simp
  have e : (fun o => fderiv ℝ (F o) w) = fun o =>
      ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (fderiv ℝ (F o) w (b i)) :=
    funext fun o => h2 _
  rw [e]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  have c : Continuous fun y : G => (LinearMap.toContinuousLinearMap (b.coord i)).smulRight y := by
    fun_prop
  exact c.comp_stronglyMeasurable (h1 _)

theorem stronglyMeasurable_iteratedFDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Ω → Z → G} (hF : ∀ w, StronglyMeasurable fun o => F o w) (hd : ∀ o, ContDiff ℝ ∞ (F o)) (k : ℕ) (w : Z) :
    StronglyMeasurable fun o => iteratedFDeriv ℝ k (F o) w := by
  induction k generalizing w with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (LinearIsometryEquiv.continuous _).comp_stronglyMeasurable (hF w)
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine (LinearIsometryEquiv.continuous _).comp_stronglyMeasurable ?_
    exact stronglyMeasurable_fderiv ih (fun o => (hd o).differentiable_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top k)) w

/-- All derivatives pass under the integral. -/
theorem smooth_integral {F : Ω → Z → ℝ} (hF : ∀ w, Measurable fun o => F o w)
    (hd : ∀ o, ContDiff ℝ ∞ (F o)) {b : ℕ → Ω → ℝ} (hi : ∀ k, Integrable (b k) μ) {x : Z}
    (hb : ∀ k o, ∀ w ∈ Metric.ball x 1, ‖iteratedFDeriv ℝ k (F o) w‖ ≤ b k o) :
    ContDiffAt ℝ ∞ (fun w => ∫ o, F o w ∂μ) x ∧
      ∀ k, iteratedFDeriv ℝ k (fun w => ∫ o, F o w ∂μ) x = ∫ o, iteratedFDeriv ℝ k (F o) x ∂μ := by
  have H := hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (n := ∞) (μ := μ) (bound := b)
    (F := fun w o => F o w) (p := fun w o => ftaylorSeries ℝ (F o) w) (s := Metric.ball x 1)
    Metric.isOpen_ball
    (fun w _ i _ => (stronglyMeasurable_iteratedFDeriv (fun w => (hF w).stronglyMeasurable) hd i w).aestronglyMeasurable)
    (.of_forall fun o w hw i _ => hb i o w hw) (fun i _ => hi i)
    (.of_forall fun o => ((hd o).ftaylorSeries.hasFTaylorSeriesUpToOn _))
  have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self one_pos
  refine ⟨H.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hx), fun k => ?_⟩
  have := H.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by exact_mod_cast le_top)
    Metric.isOpen_ball.uniqueDiffOn hx
  rw [← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx, ← this]
  rfl

end integral

section limit

omit [FiniteDimensional ℝ Z] in
theorem landau {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : Z → G}
    (d1 : Differentiable ℝ F) {x : Z} {a b t : ℝ} (h0 : 0 < t) (h1 : t < 1) (b0 : 0 ≤ b)
    (ha : ∀ y ∈ Metric.ball x 1, ‖F y‖ ≤ a)
    (lip : ∀ y ∈ Metric.closedBall x t, ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ b * t) :
    ‖fderiv ℝ F x‖ ≤ 2 * a / t + b * t := by
  have xm : x ∈ Metric.ball x 1 := Metric.mem_ball_self one_pos
  have a0 : 0 ≤ a := (norm_nonneg _).trans (ha x xm)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have sub : Metric.closedBall x t ⊆ Metric.ball x 1 := Metric.closedBall_subset_ball h1
  have ym : x + t • v ∈ Metric.closedBall x t := by
    simp [norm_smul, hv, abs_of_pos h0]
  have k := (convex_closedBall x t).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ)
    (f := F) (φ := fderiv ℝ F x) (fun y _ => (d1 y).hasFDerivAt.hasFDerivWithinAt) lip
    (Metric.mem_closedBall_self h0.le) ym
  have e : t • fderiv ℝ F x v = F (x + t • v) - F x -
      (F (x + t • v) - F x - fderiv ℝ F x (x + t • v - x)) := by
    rw [add_sub_cancel_left, map_smul]; abel
  have n1 : t * ‖fderiv ℝ F x v‖ ≤ a + a + b * t * t := by
    calc t * ‖fderiv ℝ F x v‖ = ‖t • fderiv ℝ F x v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      _ ≤ ‖F (x + t • v) - F x‖ + ‖F (x + t • v) - F x - fderiv ℝ F x (x + t • v - x)‖ := by
          rw [e]; exact norm_sub_le _ _
      _ ≤ a + a + b * t * t := by
          refine add_le_add ((norm_sub_le _ _).trans (add_le_add (ha _ (sub ym)) (ha _ xm)))
            (k.trans (le_of_eq ?_))
          rw [add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs, abs_of_pos h0, mul_one]
  rw [← mul_le_mul_iff_right₀ h0]
  refine n1.trans (le_of_eq ?_)
  field_simp; ring

/-- Uniform Cauchy property of a sequence on every ball around `0`. -/
def LocCauchy {G : Type*} [NormedAddCommGroup G] (f : ℕ → Z → G) : Prop :=
  ∀ r : ℝ, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ Metric.ball (0 : Z) r, ‖f m x - f n x‖ ≤ ε

omit [FiniteDimensional ℝ Z] in
theorem locCauchy_deriv {f : ℕ → Z → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hb : ∀ (k : ℕ) (r : ℝ), ∃ B, ∀ n, ∀ x ∈ Metric.ball (0 : Z) r, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B)
    (hc : LocCauchy f) (k : ℕ) : LocCauchy fun n => iteratedFDeriv ℝ k (f n) := by
  induction k with
  | zero =>
    intro r ε hε
    obtain ⟨N, hN⟩ := hc r ε hε
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have := hN m hm n hn x hx
    rw [← iteratedFDeriv_sub_apply (i := 0) ((hf m).contDiffAt.of_le (by simp))
      ((hf n).contDiffAt.of_le (by simp)), norm_iteratedFDeriv_zero]
    exact this
  | succ k ih =>
    intro r ε hε
    obtain ⟨B, hB⟩ := hb (k + 2) (r + 1)
    have B0 : 0 ≤ max B 0 := le_max_right _ _
    obtain ⟨t, t0, t1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * max B 0 * t ≤ ε / 2 := by
      refine ⟨min (1 / 2) (ε / (4 * (max B 0 + 1))), by positivity,
        (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      have := min_le_right (1 / 2 : ℝ) (ε / (4 * (max B 0 + 1)))
      calc _ ≤ 2 * max B 0 * (ε / (4 * (max B 0 + 1))) := by gcongr
        _ ≤ 2 * (max B 0 + 1) * (ε / (4 * (max B 0 + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp; ring
    obtain ⟨N, hN⟩ := ih (r + 1) (ε * t / 4) (by positivity)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have hsub : ∀ y ∈ Metric.ball x 1, y ∈ Metric.ball (0 : Z) (r + 1) := fun y hy => by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [mem_ball_iff_norm] at hy
      calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < _ := by linarith
    set D : Z → ℝ := f m - f n with hD
    have cD : ContDiff ℝ ∞ D := (hf m).sub (hf n)
    have e : ∀ (j : ℕ) y, iteratedFDeriv ℝ j D y =
        iteratedFDeriv ℝ j (f m) y - iteratedFDeriv ℝ j (f n) y := fun j y =>
      iteratedFDeriv_sub_apply ((hf m).contDiffAt.of_le (by exact_mod_cast le_top))
        ((hf n).contDiffAt.of_le (by exact_mod_cast le_top))
    have dD : ∀ j : ℕ, Differentiable ℝ (iteratedFDeriv ℝ j D) := fun j =>
      cD.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)
    have L := landau (dD k) (x := x) (a := ε * t / 4) (b := 2 * max B 0) t0 t1 (by positivity)
      (fun y hy => by rw [e]; exact hN m hm n hn y (hsub y hy)) (fun y hy => by
        have iso : ‖fderiv ℝ (iteratedFDeriv ℝ k D) y - fderiv ℝ (iteratedFDeriv ℝ k D) x‖ =
            ‖iteratedFDeriv ℝ (k + 1) D y - iteratedFDeriv ℝ (k + 1) D x‖ := by
          have q := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Z) ℝ).symm.dist_map
            (fderiv ℝ (iteratedFDeriv ℝ k D) y) (fderiv ℝ (iteratedFDeriv ℝ k D) x)
          rw [dist_eq_norm, dist_eq_norm] at q
          exact q.symm
        rw [iso]
        have := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (f := iteratedFDeriv ℝ (k + 1) D) (C := 2 * max B 0) (fun y _ => dD (k + 1) y)
          (fun y hy => by
            have hy := hsub y (Metric.closedBall_subset_ball t1 hy)
            rw [norm_fderiv_iteratedFDeriv, e]
            refine (norm_sub_le _ _).trans ?_
            have h1 := (hB m y hy).trans (le_max_left B 0)
            have h2 := (hB n y hy).trans (le_max_left B 0)
            linarith) (Metric.mem_closedBall_self t0.le) hy
        refine this.trans ?_
        gcongr
        simpa [dist_eq_norm] using hy)
    rw [norm_fderiv_iteratedFDeriv, e] at L
    refine L.trans ?_
    have : 2 * (ε * t / 4) / t = ε / 2 := by field_simp; ring
    rw [this]; linarith

theorem smooth_limit {f : ℕ → Z → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hb : ∀ (k : ℕ) (r : ℝ), ∃ B, ∀ n, ∀ x ∈ Metric.ball (0 : Z) r, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ B)
    (hc : LocCauchy f) : ∃ g : Z → ℝ, ContDiff ℝ ∞ g ∧ ∀ (k : ℕ) (x : Z),
      Tendsto (fun n => iteratedFDeriv ℝ k (f n) x) atTop (𝓝 (iteratedFDeriv ℝ k g x)) := by
  have hC := fun k => locCauchy_deriv hf hb hc k
  have lim : ∀ (k : ℕ) (x : Z), ∃ y, Tendsto (fun n => iteratedFDeriv ℝ k (f n) x) atTop (𝓝 y) := by
    intro k x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hC k (‖x‖ + 1) (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]
      exact (hN m hm n hn x (by simp)).trans_lt (half_lt_self hε)⟩
  choose p hp using lim
  have unif : ∀ k, TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ k (f n)) (p k) atTop univ := by
    intro k
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x _
    refine ⟨Metric.ball 0 (‖x‖ + 1), mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by simp)), ?_⟩
    obtain ⟨N, hN⟩ := hC k (‖x‖ + 1) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn y hy
    have : Tendsto (fun m => ‖iteratedFDeriv ℝ k (f m) y - iteratedFDeriv ℝ k (f n) y‖) atTop
        (𝓝 ‖p k y - iteratedFDeriv ℝ k (f n) y‖) := ((hp k y).sub_const _).norm
    have := le_of_tendsto this ((eventually_ge_atTop N).mono fun m hm => hN m hm n hn y hy)
    rw [dist_eq_norm]; linarith
  let g : Z → ℝ := fun x => (p 0 x) 0
  have H : HasFTaylorSeriesUpTo ∞ g (fun x k => p k x) := by
    refine ⟨fun x => rfl, fun k _ x => ?_, fun k _ => ?_⟩
    · have := hasFDerivAt_of_tendstoLocallyUniformlyOn (𝕜 := ℝ) isOpen_univ
        (f := fun n => iteratedFDeriv ℝ k (f n)) (g := p k)
        (f' := fun n x => fderiv ℝ (iteratedFDeriv ℝ k (f n)) x)
        (g' := fun x => (p (k + 1) x).curryLeft) (l := atTop) (x := x) ?_
        (fun n x _ => ((hf n).differentiable_iteratedFDeriv
          (by exact_mod_cast ENat.natCast_lt_top k) x).hasFDerivAt) (fun x _ => hp k x) (mem_univ x)
      · exact this
      · simp only [fderiv_iteratedFDeriv]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Z)
          ℝ).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (unif (k + 1))
    · rw [← continuousOn_univ]
      exact (unif k).continuousOn (.of_forall fun n =>
        ((hf n).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn)
  refine ⟨g, H.contDiff, fun k x => ?_⟩
  have := H.eq_iteratedFDeriv (m := k) (by exact_mod_cast le_top) x
  rw [← this]; exact hp k x

end limit

end RTS.SmoothTools
