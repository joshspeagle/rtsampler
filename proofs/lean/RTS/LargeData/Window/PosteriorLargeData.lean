import RTS.LargeData.Window.PotentialNearMinimum

/-!
# The posterior for large data sets (paper: `thm:large-data`, the posterior)

`post L` is the law with density proportional to `exp (-L)`, and `gauss H m` the normal law `N(m, H⁻¹)`. Under the assumptions `Pot` of `BigPostPot` the means of
every function `|f| ≤ 1 + N |x - m|²` under the posterior and under `N(m, (N H)⁻¹)` differ by at most `C / √N`, where `C` depends on the constants in `Pot` and on
the space only.

* `weighted`: the densities are integrable with the weight `1 + N |x - m|²`.
* `general`: the comparison of all such means.

`BigPost` applies the result to a data set with a convex loss.
-/

open MeasureTheory Measure Real Filter Topology Set
open scoped RealInnerProductSpace

namespace RTS.BigPostGen

open BigPostLaw BigPostPot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The law with density proportional to `exp (-L)`. -/
noncomputable def post (L : E → ℝ) : Measure E := volume.tilted fun x => -L x

/-- The normal law `N(m, H⁻¹)`. -/
noncomputable def gauss (H : E →L[ℝ] E) (m : E) : Measure E := volume.tilted fun x => -(⟪H (x - m), x - m⟫ / 2)

theorem gauss_smul (H : E →L[ℝ] E) (m : E) (N : ℝ) : gauss (N • H) m = volume.tilted fun x => -(N / 2 * ⟪H (x - m), x - m⟫) := by
  unfold gauss
  congr 1
  funext x
  rw [_root_.smul_apply, real_inner_smul_left]; ring

/-- The densities are integrable, also with the weight `1 + N |x - m|²`. -/
theorem weighted {L : E → ℝ} {m : E} {H : E →L[ℝ] E} {N κ l r a : ℝ} (P : Pot L m H N κ l r a) :
    Integrable (fun x => (1 + N * ‖x - m‖ ^ 2) * exp (-(L x - L m))) ∧
      Integrable fun x => (1 + N * ‖x - m‖ ^ 2) * exp (-(N / 2 * ⟪H (x - m), x - m⟫)) := by
  have s0 : 0 < √N := zero_lt_one.trans_le P.s1
  have iφ := (int_scale (int_poly_exp (E := E) P.a0 5) s0.ne' m).const_mul (exp (a ^ 2 / l))
  have cL := P.cont
  have N0 : 0 ≤ N := zero_le_one.trans P.N1
  have hw : ∀ x, 1 + N * ‖x - m‖ ^ 2 ≤ (1 + √N * ‖x - m‖) ^ 5 := fun x => by
    have t0 : 0 ≤ √N * ‖x - m‖ := by positivity
    have h1 : 1 + N * ‖x - m‖ ^ 2 ≤ (1 + √N * ‖x - m‖) ^ 2 := by nlinarith [P.sN]
    exact h1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have nn : ∀ x, ‖√N • (x - m)‖ = √N * ‖x - m‖ := fun x => by rw [norm_smul, norm_eq_abs, abs_of_pos s0]
  have key : ∀ (g : E → ℝ), Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ exp (a ^ 2 / l) * exp (-(a * (√N * ‖x - m‖)))) →
      Integrable fun x => (1 + N * ‖x - m‖ ^ 2) * g x := fun g cg g0 hg => by
    refine iφ.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have w0 : 0 ≤ 1 + N * ‖x - m‖ ^ 2 := by positivity
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg w0 (g0 x)), nn]
    calc (1 + N * ‖x - m‖ ^ 2) * g x ≤ (1 + √N * ‖x - m‖) ^ 5 * (exp (a ^ 2 / l) * exp (-(a * (√N * ‖x - m‖)))) :=
          mul_le_mul (hw x) (hg x) (g0 x) (by positivity)
      _ = _ := by ring
  exact ⟨key _ (by fun_prop) (fun x => (exp_pos _).le) fun x => (P.upper x).1, key _ (by fun_prop) (fun x => (exp_pos _).le) fun x => (P.upper x).2⟩

/-- **The posterior and its normal approximation.** The means of all functions with `|f| ≤ 1 + N |x - m|²` differ by at most `C / √N`, and `C` depends only on the
constants of the assumptions and on the space. -/
theorem general (κ l r a : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {L : E → ℝ} {m : E} {H : E →L[ℝ] E} {N : ℝ}, Pot L m H N κ l r a →
    ∀ f : E → ℝ, AEStronglyMeasurable f volume → (∀ x, |f x| ≤ 1 + N * ‖x - m‖ ^ 2) →
      |∫ x, f x ∂post L - ∫ x, f x ∂gauss (N • H) m| ≤ C / √N := by
  by_cases hc : 0 ≤ κ ∧ 0 < l ∧ 0 < r ∧ 0 < a
  swap
  · exact ⟨0, le_rfl, fun P => absurd ⟨P.κ0, P.l0, P.r0, P.a0⟩ hc⟩
  obtain ⟨κ0, l0, r0, a0⟩ := hc
  set φ : E → ℝ := fun u => (1 + ‖u‖) ^ 5 * exp (-(a * ‖u‖)) with hφ
  have iφ : Integrable φ := int_poly_exp a0 5
  set D := exp (a ^ 2 / l) with hD
  have D0 : 0 < D := exp_pos _
  set b := exp (-(κ * r ^ 2 + κ * r ^ 3)) with hb
  have b0 : 0 < b := exp_pos _
  set ψ : E → ℝ := (Metric.closedBall 0 r).indicator fun _ => b with hψ
  have iψ : Integrable ψ := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const (by exact (isCompact_closedBall (0 : E) r).measure_lt_top.ne))
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ u, φ u := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ u, ψ u := ⟨_, rfl⟩
  have I0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun u => by positivity
  have J0 : 0 < J := by
    rw [hJ, hψ, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul]
    refine mul_pos ?_ b0
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ r0).ne' (isCompact_closedBall (0 : E) r).measure_lt_top.ne
  refine ⟨(κ + 1 / r) * D * I / J + D * I * ((κ + 1 / r) * D * I) / J ^ 2, by positivity, fun {L m H N} P f mf hf => ?_⟩
  have s0 : 0 < √N := zero_lt_one.trans_le P.s1
  have N0 : 0 ≤ N := zero_le_one.trans P.N1
  have cL := P.cont
  obtain ⟨K, hK⟩ : ∃ K, K = |(√N ^ Module.finrank ℝ E)⁻¹| := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have eφ : ∫ x, φ (√N • (x - m)) = K * I := by rw [hK, hI]; exact integral_scale φ (√N) m
  have eψ : ∫ x, ψ (√N • (x - m)) = K * J := by rw [hK, hJ]; exact integral_scale ψ (√N) m
  have jφ : Integrable fun x => φ (√N • (x - m)) := int_scale iφ s0.ne' m
  have jψ : Integrable fun x => ψ (√N • (x - m)) := int_scale iψ s0.ne' m
  have nn : ∀ x, ‖√N • (x - m)‖ = √N * ‖x - m‖ := fun x => by rw [norm_smul, norm_eq_abs, abs_of_pos s0]
  have hw2 : ∀ x, 1 + N * ‖x - m‖ ^ 2 ≤ (1 + √N * ‖x - m‖) ^ 2 := fun x => by
    have t0 : 0 ≤ √N * ‖x - m‖ := by positivity
    nlinarith [P.sN]
  have hw1 : ∀ x, 1 ≤ 1 + N * ‖x - m‖ ^ 2 := fun x => le_add_of_nonneg_right (by positivity)
  obtain ⟨ip, iq⟩ := weighted P
  -- the weighted difference of the densities
  have hd : ∀ x, (1 + N * ‖x - m‖ ^ 2) * |exp (-(L x - L m)) - exp (-(N / 2 * ⟪H (x - m), x - m⟫))| ≤
      1 / √N * ((κ + 1 / r) * D) * φ (√N • (x - m)) := fun x => by
    simp only [hφ, nn]
    calc _ ≤ (1 + √N * ‖x - m‖) ^ 2 * (1 / √N * ((κ + 1 / r) * D) * ((1 + √N * ‖x - m‖) ^ 3 * exp (-(a * (√N * ‖x - m‖))))) :=
          mul_le_mul (hw2 x) (P.close x) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have id : Integrable fun x => (1 + N * ‖x - m‖ ^ 2) * |exp (-(L x - L m)) - exp (-(N / 2 * ⟪H (x - m), x - m⟫))| :=
    (jφ.const_mul _).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (zero_le_one.trans (hw1 x)) (abs_nonneg _))]; exact hd x)
  have hδ : ∫ x, (1 + N * ‖x - m‖ ^ 2) * |exp (-(L x - L m)) - exp (-(N / 2 * ⟪H (x - m), x - m⟫))| ≤ K * ((κ + 1 / r) * D * I) / √N := by
    calc _ ≤ ∫ x, 1 / √N * ((κ + 1 / r) * D) * φ (√N • (x - m)) := integral_mono id (jφ.const_mul _) hd
      _ = _ := by rw [integral_const_mul, eφ]; ring
  have hM : ∫ x, (1 + N * ‖x - m‖ ^ 2) * exp (-(L x - L m)) ≤ K * (D * I) := by
    calc _ ≤ ∫ x, D * φ (√N • (x - m)) := integral_mono ip (jφ.const_mul _) fun x => by
          simp only [hφ, nn]
          have t0 : 0 ≤ √N * ‖x - m‖ := by positivity
          calc _ ≤ (1 + √N * ‖x - m‖) ^ 5 * (D * exp (-(a * (√N * ‖x - m‖)))) :=
                mul_le_mul ((hw2 x).trans (pow_le_pow_right₀ (by linarith) (by norm_num))) (P.upper x).1 (exp_pos _).le (by positivity)
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul, eφ]; ring
  -- the lower bounds of the normalizing constants
  have low : ∀ g : E → ℝ, Integrable g → (∀ x, 0 ≤ g x) → (∀ x, √N * ‖x - m‖ ≤ r → b ≤ g x) → K * J ≤ ∫ x, g x := fun g ig g0 hg => by
    rw [← eψ]
    refine integral_mono jψ ig fun x => ?_
    simp only [hψ, indicator]
    split_ifs with h
    · rw [mem_closedBall_zero_iff, nn] at h; exact hg x h
    · exact g0 x
  have ip0 : Integrable fun x => exp (-(L x - L m)) := ip.mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact le_mul_of_one_le_left (exp_pos _).le (hw1 x))
  have iq0 : Integrable fun x => exp (-(N / 2 * ⟪H (x - m), x - m⟫)) := iq.mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact le_mul_of_one_le_left (exp_pos _).le (hw1 x))
  have h := ratio (μ := volume) (p := fun x => exp (-(L x - L m))) (q := fun x => exp (-(N / 2 * ⟪H (x - m), x - m⟫)))
    (w := fun x => 1 + N * ‖x - m‖ ^ 2) (fun x => (exp_pos _).le) hw1 mf (by fun_prop) (by fun_prop) hf ip id (mul_pos K0 J0)
    (low _ ip0 (fun x => (exp_pos _).le) fun x hx => (P.lower hx).1) (low _ iq0 (fun x => (exp_pos _).le) fun x hx => (P.lower hx).2) hM hδ
  rw [gauss_smul, post, mean_tilted L f (L m), mean_tilted (fun x => N / 2 * ⟪H (x - m), x - m⟫) f 0]
  simp only [sub_zero]
  refine h.trans (le_of_eq ?_)
  field_simp

end RTS.BigPostGen
