import RTS.Dynamics.Flow.StepsToFlow
import RTS.Dynamics.Flow.FrequencyOfTarget
import RTS.Dynamics.GaussianEnergy.KdkEnergyError

/-!
# Second-order convergence of the steps to the flow

For a `C²` field `F` (a potential `L ∈ C³`), `K` DKD or KDK steps of arc `S/K` differ from the flow at
arc `S` by at most `C (S/K)²`, uniformly for `|x₀| ≤ R`. One DKD step agrees with the flow through the
second order. `K` KDK steps are `K - 1` DKD steps between two half steps.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

namespace RTS.FlowRate

open RTS.Sampler RTS.FlowMap RTS.FlowSteps

/-- Taylor's formula of the second order for a curve. -/
theorem taylor_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ g k : ℝ → V} {h C : ℝ}
    (h0 : 0 ≤ h) (hC : 0 ≤ C) (hγ : ∀ t ∈ Icc 0 h, HasDerivAt γ (g t) t)
    (hg : ∀ t ∈ Icc 0 h, HasDerivAt g (k t) t) (hb : ∀ t ∈ Icc 0 h, ‖k t - k 0‖ ≤ C) :
    ‖γ h - γ 0 - h • g 0 - (h ^ 2 / 2) • k 0‖ ≤ C * h ^ 2 := by
  have h1 : ∀ t ∈ Icc 0 h, ‖g t - g 0 - t • k 0‖ ≤ C * h := fun t ht =>
    (taylor_one ht.1 (fun r hr => hg r ⟨hr.1, hr.2.trans ht.2⟩)
      fun r hr => hb r ⟨hr.1, hr.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left ht.2 hC)
  have hd : ∀ t ∈ Icc 0 h, HasDerivAt (fun t => γ t - (t ^ 2 / 2) • k 0) (g t - t • k 0) t := by
    intro t ht
    have : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    exact (hγ t ht).fun_sub (this.smul_const (k 0))
  have := taylor_one h0 hd (C := C * h) fun t ht => by
    have e : g t - t • k 0 - (g 0 - (0 : ℝ) • k 0) = g t - g 0 - t • k 0 := by module
    rw [e]; exact h1 t ht
  have e : γ h - (h ^ 2 / 2) • k 0 - (γ 0 - ((0 : ℝ) ^ 2 / 2) • k 0) - h • (g 0 - (0 : ℝ) • k 0) =
      γ h - γ 0 - h • g 0 - (h ^ 2 / 2) • k 0 := by module
  rw [e] at this
  exact this.trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of `P_u w` along `u' = P_u w`. -/
noncomputable def bend (w u : E) : E := (2 * ⟪u, w⟫ ^ 2 - ‖w‖ ^ 2) • u - ⟪u, w⟫ • w

theorem hasDerivAt_tang {W U : ℝ → E} {W' U' : E} {t : ℝ} (hW : HasDerivAt W W' t)
    (hU : HasDerivAt U U' t) : HasDerivAt (fun t => tang (W t) (U t))
      (tang W' (U t) - ⟪U', W t⟫ • U t - ⟪U t, W t⟫ • U') t := by
  have h := hW.fun_sub ((hU.inner ℝ hW).smul hU)
  refine h.congr_deriv ?_
  simp only [tang]; module

theorem bend_eq (w u : E) : -(⟪tang w u, w⟫ • u) - ⟪u, w⟫ • tang w u = bend w u := by
  have : ⟪tang w u, w⟫ = ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
    rw [tang, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring
  rw [this, tang, bend]; module

theorem abs_inner_dir {u : E} (hu : ‖u‖ = 1) (w : E) : |⟪u, w⟫| ≤ ‖w‖ := by
  have := norm_inner_le_norm (𝕜 := ℝ) u w
  rwa [hu, one_mul] at this

theorem bend_dir (w : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖bend w v - bend w u‖ ≤ 8 * ‖w‖ ^ 2 * ‖v - u‖ := by
  have e : bend w v - bend w u = (2 * ⟪v, w⟫ ^ 2 - ‖w‖ ^ 2) • (v - u) +
      ((2 * (⟪v, w⟫ + ⟪u, w⟫) * ⟪v - u, w⟫) • u - ⟪v - u, w⟫ • w) := by
    simp only [bend, inner_sub_left]; module
  have a1 := abs_inner_dir hv w
  have a2 := abs_inner_dir hu w
  have a3 : |⟪v - u, w⟫| ≤ ‖v - u‖ * ‖w‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
  have n := norm_nonneg w
  have d := norm_nonneg (v - u)
  have b1 : |2 * ⟪v, w⟫ ^ 2 - ‖w‖ ^ 2| ≤ ‖w‖ ^ 2 := by
    have : ⟪v, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; gcongr
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪v, w⟫]
  have b2 : |2 * (⟪v, w⟫ + ⟪u, w⟫) * ⟪v - u, w⟫| ≤ 2 * (‖w‖ + ‖w‖) * (‖v - u‖ * ‖w‖) := by
    rw [abs_mul, abs_mul, abs_two]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sub_le _ _)).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, hu, mul_one]
  nlinarith [mul_le_mul_of_nonneg_right b1 d, mul_le_mul_of_nonneg_right a3 n,
    mul_nonneg (sq_nonneg ‖w‖) d]

theorem bend_field (w w' : E) {u : E} (hu : ‖u‖ = 1) :
    ‖bend w u - bend w' u‖ ≤ 4 * (‖w‖ + ‖w'‖) * ‖w - w'‖ := by
  have e : bend w u - bend w' u =
      (2 * (⟪u, w⟫ + ⟪u, w'⟫) * ⟪u, w - w'⟫ - (‖w‖ + ‖w'‖) * (‖w‖ - ‖w'‖)) • u -
        (⟪u, w - w'⟫ • w + ⟪u, w'⟫ • (w - w')) := by
    simp only [bend, inner_sub_right]; module
  have a1 := abs_inner_dir hu w
  have a2 := abs_inner_dir hu w'
  have a3 := abs_inner_dir hu (w - w')
  have a4 := abs_norm_sub_norm_le w w'
  have n := norm_nonneg w
  have n' := norm_nonneg w'
  have d := norm_nonneg (w - w')
  have b2 : |2 * (⟪u, w⟫ + ⟪u, w'⟫) * ⟪u, w - w'⟫| ≤ 2 * (‖w‖ + ‖w'‖) * ‖w - w'‖ := by
    rw [abs_mul, abs_mul, abs_two]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have b3 : |(‖w‖ + ‖w'‖) * (‖w‖ - ‖w'‖)| ≤ (‖w‖ + ‖w'‖) * ‖w - w'‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, hu, mul_one]
  have c1 := abs_sub (2 * (⟪u, w⟫ + ⟪u, w'⟫) * ⟪u, w - w'⟫) ((‖w‖ + ‖w'‖) * (‖w‖ - ‖w'‖))
  nlinarith [mul_le_mul_of_nonneg_right a3 n, mul_le_mul_of_nonneg_right a2 d]

theorem bend_smul (a : ℝ) (w u : E) : bend (a • w) u = a ^ 2 • bend w u := by
  simp only [bend, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; module

/-- One kick through the second order in the arc. -/
theorem kick_est2 (w : E) (u : Dir E) :
    ‖(KK w u : E) - u - tang w u - (1 / 2 : ℝ) • bend w u‖ ≤ 8 * ‖w‖ ^ 3 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [KK_zero, tang, bend]
  have he := (polar hw).1
  have ha := (polar hw).2
  have hu := norm_dir u
  set e := ‖w‖⁻¹ • w with e_def
  set U : ℝ → E := fun t => kick (t * ‖w‖) e u with U_def
  have hd : ∀ t, HasDerivAt U (tang w (U t)) t := by
    intro t
    have := hasDerivAt_kick ‖w‖ t he hu
    rwa [ha] at this
  have nU : ∀ t, ‖U t‖ = 1 := fun t => norm_kick _ he hu
  have U0 : U 0 = u := by simp [U_def]
  have U1 : U 1 = KK w u := by simp [U_def, KK, e_def]
  have hd2 : ∀ t, HasDerivAt (fun t => tang w (U t)) (bend w (U t)) t := fun t => by
    refine (hasDerivAt_tang (hasDerivAt_const t w) (hd t)).congr_deriv ?_
    rw [← bend_eq]; simp [tang]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖U t - U 0‖ ≤ ‖w‖ := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := ‖w‖)
      (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => norm_tang_le w (nU r)) convex_univ
      (Set.mem_univ 0) (Set.mem_univ t)
    refine this.trans ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (norm_nonneg _) ht.2
  have := taylor_two (zero_le_one) (by positivity) (fun t _ => hd t) (fun t _ => hd2 t)
    (C := 8 * ‖w‖ ^ 3) fun t ht => by
      refine (bend_dir w (nU 0) (nU t)).trans ?_
      have := mul_le_mul_of_nonneg_left (h1 t ht) (by positivity : 0 ≤ 8 * ‖w‖ ^ 2)
      exact this.trans_eq (by ring)
  simpa [U0, U1] using this

variable [FiniteDimensional ℝ E] {F : E → E}

/-- The second derivative of the direction along a ray. -/
noncomputable def acc (F : E → E) (p : E × E) : E := tang (fderiv ℝ F p.1 p.2) p.2 + bend (F p.1) p.2

omit [FiniteDimensional ℝ E] in
theorem contDiff_acc (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (acc F) := by
  have h0 : ContDiff ℝ 1 fun p : E × E => F p.1 := (hF.of_le (by norm_num)).comp contDiff_fst
  have h1 : ContDiff ℝ 1 fun p : E × E => fderiv ℝ F p.1 p.2 :=
    ((hF.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst).clm_apply contDiff_snd
  have h2 : ContDiff ℝ 1 fun p : E × E => ⟪p.2, F p.1⟫ := contDiff_snd.inner ℝ h0
  have h3 : ContDiff ℝ 1 fun p : E × E => ⟪p.2, fderiv ℝ F p.1 p.2⟫ := contDiff_snd.inner ℝ h1
  have h4 : ContDiff ℝ 1 fun p : E × E => ‖F p.1‖ ^ 2 := h0.norm_sq ℝ
  unfold acc tang bend
  exact (h1.sub (h3.smul contDiff_snd)).add
    ((((contDiff_const.mul (h2.pow 2)).sub h4).smul contDiff_snd).sub (h2.smul h0))

/-- The constants of the field on a ball. -/
theorem bounds (hF : ContDiff ℝ 2 F) (R : ℝ) : ∃ M, 0 ≤ M ∧ (∀ x, ‖x‖ ≤ R → ‖F x‖ ≤ M) ∧
    (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ M * ‖x - y‖) ∧
    (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ M * ‖y - x‖ ^ 2) ∧
    (∀ p ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) 1, ‖acc F p‖ ≤ M) ∧
    ∀ p ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) 1, ∀ q ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) 1,
      ‖acc F p - acc F q‖ ≤ M * ‖p - q‖ := by
  have lF : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  have dF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have cB : IsCompact (closedBall (0 : E) R ×ˢ closedBall (0 : E) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, M0, m1, m2⟩ := ball_bounds lF R
  obtain ⟨K, hK⟩ := (dF.locallyLipschitz.locallyLipschitzOn (s := closedBall 0
    R)).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨A, hA⟩ := cB.exists_bound_of_continuousOn (contDiff_acc hF).continuous.continuousOn
  obtain ⟨K', hK'⟩ := ((contDiff_acc hF).locallyLipschitz.locallyLipschitzOn (s := closedBall (0 : E) R ×ˢ
    closedBall (0 : E) 1)).exists_lipschitzOnWith_of_compact cB
  have A0 := le_max_right A 0
  have K0 := K.2
  have K0' := K'.2
  refine ⟨M + K + max A 0 + K', by positivity, fun x hx => (m1 x hx).trans (by linarith),
    fun x y hx hy => (m2 x y hx hy).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun x y hx hy => ?_, fun p hp => (hA p hp).trans (by linarith [le_max_left A 0]), fun p hp q hq =>
      (hK'.norm_sub_le hp hq).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (x + t • (y - x))) (fderiv ℝ F (x + t • (y - x)) (y - x)) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact ((hF.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t h1
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ closedBall (0 : E) R := fun t ht => by
    have := (convex_closedBall (0 : E) R) (by simpa using hx : x ∈ closedBall (0 : E) R)
      (by simpa using hy : y ∈ closedBall (0 : E) R) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert this using 1; module
  have := taylor_one (zero_le_one) (fun t _ => hd t) (C := K * ‖y - x‖ ^ 2) fun t ht => by
    refine (ContinuousLinearMap.le_opNorm
      (fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F (x + (0 : ℝ) • (y - x))) (y - x)).trans ?_
    have h1 := hK.norm_sub_le (hb t ht) (hb 0 ⟨le_rfl, zero_le_one⟩)
    have e : x + t • (y - x) - (x + (0 : ℝ) • (y - x)) = t • (y - x) := by module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    have h2 : (K : ℝ) * (t * ‖y - x‖) ≤ K * ‖y - x‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) K0
    calc _ ≤ K * ‖y - x‖ * ‖y - x‖ := mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
      _ = _ := by ring
  simp only [one_smul, zero_smul, add_zero, mul_one, add_sub_cancel] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem hasDerivAt_T (hF : ContDiff ℝ 2 F) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => tang (F (flow F t z).1) (flow F t z).2) (acc F (emb (flow F t z))) t := by
  have lF : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  obtain ⟨d1, d2⟩ := isRay_flow lF z t
  have dW := ((hF.differentiable (by norm_num)) (flow F t z).1).hasFDerivAt.comp_hasDerivAt t d1
  refine (hasDerivAt_tang dW d2).congr_deriv ?_
  simp only [acc, emb, Function.comp_apply]
  rw [← bend_eq]; abel

/-- The flow through the second order in the time. -/
theorem flow_local2 (hF : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      ‖(flow F h z).1 - z.1 - h • (z.2 : E) - (h ^ 2 / 2) • tang (F z.1) z.2‖ ≤ C * h ^ 3 ∧
      ‖((flow F h z).2 : E) - z.2 - h • tang (F z.1) z.2 - (h ^ 2 / 2) • acc F (emb z)‖ ≤ C * h ^ 3 := by
  have lF : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  obtain ⟨M, M0, m1, -, -, m4, m5⟩ := bounds hF (R + 1)
  refine ⟨M + M * (M + 1), by positivity, fun h h0 h1 z hz => ?_⟩
  have box : ∀ t ∈ Icc 0 h, emb (flow F t z) ∈ closedBall (0 : E) (R + 1) ×ˢ closedBall (0 : E) 1 := by
    intro t ht
    have := norm_flow_le lF t z
    rw [abs_of_nonneg ht.1] at this
    exact ⟨by rw [mem_closedBall_zero_iff]; change ‖(flow F t z).1‖ ≤ _; linarith [ht.2],
      by rw [mem_closedBall_zero_iff]; exact (norm_dir _).le⟩
  have b0 := box 0 ⟨le_rfl, h0⟩
  have fb : ∀ t ∈ Icc 0 h, ‖field F (emb (flow F t z))‖ ≤ M + 1 := fun t ht => by
    refine max_le ?_ ?_
    · change ‖((flow F t z).2 : E)‖ ≤ _; rw [norm_dir]; linarith
    · refine (norm_tang_le _ (norm_dir _)).trans ((m1 _ ?_).trans (by linarith))
      have := (box t ht).1; rwa [mem_closedBall_zero_iff] at this
  have near : ∀ t ∈ Icc 0 h, ‖emb (flow F t z) - emb (flow F 0 z)‖ ≤ (M + 1) * h := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 h) (C := M + 1)
      (fun r _ => ((isRay_flow lF z).emb r).hasDerivWithinAt) fb (convex_Icc _ _) ⟨le_rfl, h0⟩ ht
    refine this.trans ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (by linarith)
  have near2 : ∀ t ∈ Icc 0 h, ‖tang (F (flow F t z).1) ((flow F t z).2 : E) -
      tang (F (flow F 0 z).1) ((flow F 0 z).2 : E)‖ ≤ M * h := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 h) (C := M)
      (fun r _ => (hasDerivAt_T hF z r).hasDerivWithinAt) (fun r hr => m4 _ (box r hr)) (convex_Icc _ _)
      ⟨le_rfl, h0⟩ ht
    refine this.trans ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 M0
  have p1 : 0 ≤ M * h ^ 3 := by positivity
  have p2 : 0 ≤ M * (M + 1) * h ^ 3 := by positivity
  constructor
  · have := taylor_two h0 (by positivity) (fun t _ => (isRay_flow lF z t).1)
      (fun t _ => (isRay_flow lF z t).2) near2
    simp only [flow_zero lF] at this
    exact this.trans (by linarith)
  · have := taylor_two h0 (by positivity) (fun t _ => (isRay_flow lF z t).2)
      (fun t _ => hasDerivAt_T hF z t) (C := M * ((M + 1) * h)) fun t ht =>
        (m5 _ (box t ht) _ b0).trans (mul_le_mul_of_nonneg_left (near t ht) M0)
    simp only [flow_zero lF] at this
    exact this.trans (by linarith)

omit [FiniteDimensional ℝ E] in
theorem st_dkd (F : E → E) (h : ℝ) (x : E) (u : Dir E) :
    st F ((DKD 1).map (scale h)) (x, u) =
      (x + (h / 2) • (u : E) + (h / 2) • (KK (h • F (x + (h / 2) • (u : E))) u : E),
        KK (h • F (x + (h / 2) • (u : E))) u) := by
  simp only [st, DKD, List.map, scale, run, act, mul_one_div, mul_one]

/-- One DKD step through the second order in the step size. -/
theorem dkd_local2 (hF : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      ‖(st F ((DKD 1).map (scale h)) z).1 - z.1 - h • (z.2 : E) - (h ^ 2 / 2) • tang (F z.1) z.2‖ ≤
        C * h ^ 3 ∧
      ‖((st F ((DKD 1).map (scale h)) z).2 : E) - z.2 - h • tang (F z.1) z.2 -
        (h ^ 2 / 2) • acc F (emb z)‖ ≤ C * h ^ 3 := by
  obtain ⟨M, M0, m1, m2, m3, m4, -⟩ := bounds hF (R + 1)
  refine ⟨8 * M ^ 3 + 2 * M + 2 * M ^ 2, by positivity, fun h h0 h1 z hz => ?_⟩
  obtain ⟨x, u⟩ := z
  change ‖x‖ ≤ R at hz
  rw [st_dkd]
  set y : E := x + (h / 2) • (u : E) with y_def
  set w : E := h • F y with w_def
  have hu := norm_dir u
  have dy : y - x = (h / 2) • (u : E) := by rw [y_def, add_sub_cancel_left]
  have ny : ‖y - x‖ = h / 2 := by
    rw [dy, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hy : ‖y‖ ≤ R + 1 := by
    have := norm_sub_norm_le y x
    linarith
  have hx : ‖x‖ ≤ R + 1 := by linarith
  have nw : ‖w‖ ≤ h * M := by
    rw [w_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (m1 y hy) h0
  have h3 : 0 ≤ h ^ 3 := by positivity
  have mA : ‖acc F (emb (x, u))‖ ≤ M := m4 _ ⟨by rw [mem_closedBall_zero_iff]; exact hx,
    by rw [mem_closedBall_zero_iff]; exact hu.le⟩
  have t0 : ‖(KK w u : E) - u - tang w u - (1 / 2 : ℝ) • bend w u‖ ≤ 8 * M ^ 3 * h ^ 3 := by
    refine (kick_est2 w u).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg w) nw 3
    calc 8 * ‖w‖ ^ 3 ≤ 8 * (h * M) ^ 3 := by gcongr
      _ = _ := by ring
  have t1 : ‖h • tang (F y - F x - fderiv ℝ F x (y - x)) (u : E)‖ ≤ M * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    have a := (norm_tang_le (F y - F x - fderiv ℝ F x (y - x)) hu).trans (m3 x y hx hy)
    rw [ny] at a
    calc h * ‖tang (F y - F x - fderiv ℝ F x (y - x)) (u : E)‖ ≤ h * (M * (h / 2) ^ 2) := by gcongr
      _ = M * h ^ 3 / 4 := by ring
      _ ≤ _ := by linarith [mul_nonneg M0 h3]
  have t2 : ‖(h ^ 2 / 2) • (bend (F y) u - bend (F x) u)‖ ≤ 2 * M ^ 2 * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have a := bend_field (F y) (F x) hu
    have b := m2 y x hy hx
    rw [ny] at b
    calc h ^ 2 / 2 * ‖bend (F y) (u : E) - bend (F x) u‖
        ≤ h ^ 2 / 2 * (4 * (M + M) * (M * (h / 2))) := by
          gcongr
          refine a.trans ?_
          have c1 := m1 y hy
          have c2 := m1 x hx
          gcongr
      _ = _ := by ring
  have key : (KK w u : E) - u - h • tang (F x) u - (h ^ 2 / 2) • acc F (emb (x, u)) =
      ((KK w u : E) - u - tang w u - (1 / 2 : ℝ) • bend w u) +
        h • tang (F y - F x - fderiv ℝ F x (y - x)) (u : E) +
        (h ^ 2 / 2) • (bend (F y) u - bend (F x) u) := by
    rw [dy, map_smul, w_def, tang_smul, bend_smul]
    have e : tang (F y - F x - (h / 2) • fderiv ℝ F x (u : E)) (u : E) =
        tang (F y) u - tang (F x) u - (h / 2) • tang (fderiv ℝ F x (u : E)) u := by
      simp only [tang, inner_sub_right, inner_smul_right]; module
    rw [e]
    simp only [acc, emb]
    module
  have main : ‖(KK w u : E) - u - h • tang (F x) u - (h ^ 2 / 2) • acc F (emb (x, u))‖ ≤
      (8 * M ^ 3 + M + 2 * M ^ 2) * h ^ 3 := by
    rw [key]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t0 t1)) t2).trans ?_)
    exact le_of_eq (by ring)
  constructor
  · have e : y + (h / 2) • (KK w u : E) - x - h • (u : E) - (h ^ 2 / 2) • tang (F x) u =
        (h / 2) • ((KK w u : E) - u - h • tang (F x) u - (h ^ 2 / 2) • acc F (emb (x, u))) +
          (h ^ 3 / 4) • acc F (emb (x, u)) := by
      rw [y_def]; module
    change ‖y + (h / 2) • (KK w u : E) - x - h • (u : E) - (h ^ 2 / 2) • tang (F x) u‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ h / 2),
      abs_of_nonneg (by positivity : 0 ≤ h ^ 3 / 4)]
    have a : h / 2 * ‖(KK w u : E) - u - h • tang (F x) u - (h ^ 2 / 2) • acc F (emb (x, u))‖ ≤
        1 * ((8 * M ^ 3 + M + 2 * M ^ 2) * h ^ 3) :=
      mul_le_mul (by linarith) main (norm_nonneg _) zero_le_one
    have b : h ^ 3 / 4 * ‖acc F (emb (x, u))‖ ≤ h ^ 3 / 4 * M := by gcongr
    nlinarith [mul_nonneg M0 h3]
  · refine main.trans (mul_le_mul_of_nonneg_right ?_ h3)
    linarith

/-- Two expansions of the same order give the distance. -/
theorem dist_le_of {z a b : Phase E} {p q : E} {A B : ℝ} (a1 : ‖a.1 - p‖ ≤ A) (a2 : ‖(a.2 : E) - q‖ ≤ A)
    (b1 : ‖b.1 - p‖ ≤ B) (b2 : ‖(b.2 : E) - q‖ ≤ B) : dist a b ≤ A + B := by
  rw [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_le ?_ ?_
  · rw [← sub_sub_sub_cancel_right a.1 b.1 p]
    exact (norm_sub_le _ _).trans (add_le_add a1 b1)
  · rw [← sub_sub_sub_cancel_right (a.2 : E) b.2 q]
    exact (norm_sub_le _ _).trans (add_le_add a2 b2)

theorem dkd_one_step (hF : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      dist (st F ((DKD 1).map (scale h)) z) (flow F h z) ≤ C * h ^ 3 := by
  obtain ⟨C, C0, hC⟩ := dkd_local2 hF R
  obtain ⟨C', C0', hC'⟩ := flow_local2 hF R
  refine ⟨C + C', by positivity, fun h h0 h1 z hz => ?_⟩
  obtain ⟨a1, a2⟩ := hC h h0 h1 z hz
  obtain ⟨b1, b2⟩ := hC' h h0 h1 z hz
  simp only [sub_sub] at a1 a2 b1 b2
  rw [add_mul]
  exact dist_le_of (z := z) a1 a2 b1 b2

/-- `K` DKD steps of arc `S/K` follow the flow with an error of the second order in `S/K`. -/
theorem dkd_rate (hF : ContDiff ℝ 2 F) (R : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ z : Phase E, ‖z.1‖ ≤ R → ∀ k ≤ K,
      dist ((st F ((DKD 1).map (scale (S / K))))^[k] z) (flow F (k * (S / K)) z) ≤ C * (S / K) ^ 2 := by
  have lF : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  have A0 := darc_nonneg (DKD 1)
  obtain ⟨C, C0, hC⟩ := dkd_one_step hF (R + S * (darc (DKD 1) + 1))
  obtain ⟨Λ, hΛ⟩ := lipschitz_flow lF (R + S * (darc (DKD 1) + 1)) 1
  refine ⟨S * C * exp (Λ * S), by positivity, fun K K0 hK z hz k hkK => ?_⟩
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  set h : ℝ := S / K with h_def
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by rw [h_def, div_le_one K0']; exact hK
  have hKh : (K : ℝ) * h = S := by rw [h_def]; field_simp
  have key : ∀ k : ℕ, k ≤ K → dist ((st F ((DKD 1).map (scale h)))^[k] z) (flow F (k * h) z) ≤
      k * (C * h ^ 3) * exp (Λ * (k * h)) := by
    intro k
    induction k with
    | zero => intro _; simp [flow_zero lF]
    | succ k ih =>
      intro hk'
      have ih := ih (by omega)
      have kK : (k : ℝ) * h ≤ S := by
        rw [← hKh]; gcongr; exact_mod_cast (by omega : k ≤ K)
      have b1 : ‖((st F ((DKD 1).map (scale h)))^[k] z).1‖ ≤ R + S * (darc (DKD 1) + 1) := by
        have := iter_disp (F := F) (DKD 1) h0 z k
        nlinarith [mul_le_mul_of_nonneg_right kK A0]
      have b2 : ‖(flow F (k * h) z).1‖ ≤ R + S * (darc (DKD 1) + 1) := by
        have := norm_flow_le lF (k * h) z
        rw [abs_of_nonneg (by positivity)] at this
        nlinarith
      rw [Function.iterate_succ_apply', show ((k + 1 : ℕ) : ℝ) * h = k * h + h by push_cast; ring,
        flow_add lF]
      refine (dist_triangle _ (flow F h ((st F ((DKD 1).map (scale h)))^[k] z)) _).trans ?_
      have t1 := hC h h0 h1 _ b1
      have t2 := hΛ h (by rwa [abs_of_nonneg h0]) _ _ b1 b2
      rw [abs_of_nonneg h0] at t2
      have t3 : exp (Λ * h) * dist ((st F ((DKD 1).map (scale h)))^[k] z) (flow F (k * h) z) ≤
          k * (C * h ^ 3) * exp (Λ * (k * h + h)) := by
        refine (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_add, exp_add]; ring
      have t4 : C * h ^ 3 ≤ C * h ^ 3 * exp (Λ * (k * h + h)) :=
        le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
      push_cast
      nlinarith
  refine (key k hkK).trans ?_
  have kK : (k : ℝ) * h ≤ S := by rw [← hKh]; gcongr
  calc (k : ℝ) * (C * h ^ 3) * exp (Λ * (k * h)) = (k * h) * (C * h ^ 2) * exp (Λ * (k * h)) := by ring
    _ ≤ S * (C * h ^ 2) * exp (Λ * S) := by gcongr
    _ = S * C * exp (Λ * S) * h ^ 2 := by ring

/-! ### KDK by conjugation -/

/-- A half kick followed by a half drift, for the step size one. -/
noncomputable def hpre : List Sub := [.kick (1 / 2), .drift (1 / 2)]
/-- A half drift followed by a half kick, for the step size one. -/
noncomputable def hpost : List Sub := [.drift (1 / 2), .kick (1 / 2)]

theorem half_sums : (dsum hpre = 1 / 2 ∧ ksum hpre = 1 / 2 ∧ darc hpre = 1 / 2) ∧
    dsum hpost = 1 / 2 ∧ ksum hpost = 1 / 2 ∧ darc (DKD 1) = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [hpre, hpost, DKD, dsum, ksum, darc] <;> norm_num

omit [FiniteDimensional ℝ E] in
/-- KDK is `hpost` after `hpre`, and DKD is `hpre` after `hpost`. -/
theorem st_split (F : E → E) (h : ℝ) (z : Phase E) :
    st F ((KDK 1).map (scale h)) z = st F (hpost.map (scale h)) (st F (hpre.map (scale h)) z) ∧
      st F ((DKD 1).map (scale h)) z = st F (hpre.map (scale h)) (st F (hpost.map (scale h)) z) := by
  have e1 : (hpre.map (scale h)).map (fun m => (m, ())) = LargeKdk.pre h := by
    simp only [hpre, List.map, scale, LargeKdk.pre, mul_one_div]
  have e2 : (hpost.map (scale h)).map (fun m => (m, ())) = LargeKdk.post h := by
    simp only [hpost, List.map, scale, LargeKdk.post, mul_one_div]
  simp only [st, e1, e2, ← KDK_scale, ← DKD_scale]
  exact ⟨(LargeKdk.split_kdk _ h z).1, (LargeKdk.split_dkd _ h z).1⟩

omit [FiniteDimensional ℝ E] in
/-- `k + 1` KDK steps are `k` DKD steps between two half steps. -/
theorem kdk_iter (F : E → E) (h : ℝ) (k : ℕ) (z : Phase E) :
    (st F ((KDK 1).map (scale h)))^[k + 1] z =
      st F (hpost.map (scale h)) ((st F ((DKD 1).map (scale h)))^[k] (st F (hpre.map (scale h)) z)) := by
  have semi : Function.Semiconj (st F (hpre.map (scale h))) (st F ((KDK 1).map (scale h)))
      (st F ((DKD 1).map (scale h))) := fun z => by rw [(st_split F h _).1, (st_split F h _).2]
  rw [Function.iterate_succ_apply', (st_split F h _).1, semi.iterate_right k z]

theorem half_step (hF : LocallyLipschitz F) {l : List Sub} (hd : dsum l = 1 / 2) (hk : ksum l = 1 / 2)
    (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      dist (st F (l.map (scale h)) z) (flow F (h / 2) z) ≤ C * h ^ 2 := by
  obtain ⟨C, C0, hC⟩ := local_err hF l R
  obtain ⟨C', C0', hC'⟩ := flow_local hF R
  refine ⟨C + C', by positivity, fun h h0 h1 z hz => ?_⟩
  obtain ⟨a1, a2, -⟩ := hC h h0 h1 z hz
  obtain ⟨b1, b2⟩ := hC' (h / 2) (by linarith) (by linarith) z hz
  rw [hd, mul_one_div] at a1
  rw [hk, mul_one_div] at a2
  simp only [sub_sub] at a1 a2 b1 b2
  have e : C' * (h / 2) ^ 2 ≤ C' * h ^ 2 := by gcongr; linarith
  rw [add_mul]
  exact dist_le_of (z := z) a1 a2 (b1.trans e) (b2.trans e)

/-- `K` KDK steps of arc `S/K` follow the flow with an error of the second order in `S/K`. -/
theorem kdk_rate (hF : ContDiff ℝ 2 F) (R : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ z : Phase E, ‖z.1‖ ≤ R → ∀ k ≤ K,
      dist ((st F ((KDK 1).map (scale (S / K))))^[k] z) (flow F (k * (S / K)) z) ≤ C * (S / K) ^ 2 := by
  have lF : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  obtain ⟨⟨s1, s2, s3⟩, s4, s5, s6⟩ := half_sums
  obtain ⟨C₁, C10, h₁⟩ := half_step lF s1 s2 R
  obtain ⟨C₂, C20, h₂⟩ := half_step lF s4 s5 (R + 1 + S)
  obtain ⟨C₃, C30, h₃⟩ := dkd_rate hF (R + 1) hS
  obtain ⟨Λ, hΛ⟩ := lipschitz_flow lF (R + 1 + S) (S + 1)
  refine ⟨C₂ + exp (Λ * (S + 1)) * (C₃ + exp (Λ * (S + 1)) * C₁), by positivity,
    fun K K0 hK z hz k hkK => ?_⟩
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have h₃ := h₃ K K0 hK
  set h : ℝ := S / K with h_def
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by rw [h_def, div_le_one K0']; exact hK
  have hKh : (K : ℝ) * h = S := by rw [h_def]; field_simp
  rcases k with _ | j
  · simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, flow_zero lF, dist_self]
    positivity
  have jS : (j : ℝ) * h + h ≤ S := by
    rw [← hKh, ← add_one_mul]; gcongr; exact_mod_cast hkK
  have j0 : 0 ≤ (j : ℝ) * h := by positivity
  rw [kdk_iter]
  set z₁ := st F (hpre.map (scale h)) z with z1_def
  set a := (st F ((DKD 1).map (scale h)))^[j] z₁ with a_def
  have n1 : ‖z₁.1‖ ≤ R + 1 := by
    have b := st_disp (F := F) hpre h0 z
    rw [s3] at b
    have := norm_sub_norm_le z₁.1 z.1
    linarith
  have na : ‖a.1‖ ≤ R + 1 + S := by
    have b := iter_disp (F := F) (DKD 1) h0 z₁ j
    rw [s6, mul_one] at b
    linarith
  have n2 : ‖(flow F (h / 2) z).1‖ ≤ R + 1 := by
    have b := norm_flow_le lF (h / 2) z
    rw [abs_of_nonneg (by linarith)] at b
    linarith
  have n3 : ‖(flow F (j * h) (flow F (h / 2) z)).1‖ ≤ R + 1 + S := by
    have b := norm_flow_le lF (j * h) (flow F (h / 2) z)
    rw [abs_of_nonneg j0] at b
    linarith
  have ex : ∀ t, 0 ≤ t → t ≤ S + 1 → exp (Λ * |t|) ≤ exp (Λ * (S + 1)) := fun t t0 t1 => by
    rw [abs_of_nonneg t0]; gcongr
  have d4 : dist (flow F (j * h) z₁) (flow F (j * h) (flow F (h / 2) z)) ≤
      exp (Λ * (S + 1)) * (C₁ * h ^ 2) := by
    refine (hΛ (j * h) (by rw [abs_of_nonneg j0]; linarith) _ _ (by linarith) (by linarith)).trans ?_
    exact mul_le_mul (ex _ j0 (by linarith)) (h₁ h h0 h1 z hz) dist_nonneg (exp_pos _).le
  have d5 : dist a (flow F (j * h) (flow F (h / 2) z)) ≤ C₃ * h ^ 2 + exp (Λ * (S + 1)) * (C₁ * h ^ 2) :=
    (dist_triangle _ (flow F (j * h) z₁) _).trans (add_le_add (h₃ z₁ n1 j (by omega)) d4)
  have d6 : dist (flow F (h / 2) a) (flow F (h / 2) (flow F (j * h) (flow F (h / 2) z))) ≤
      exp (Λ * (S + 1)) * (C₃ * h ^ 2 + exp (Λ * (S + 1)) * (C₁ * h ^ 2)) := by
    refine (hΛ (h / 2) (by rw [abs_of_nonneg (by linarith)]; linarith) _ _ na n3).trans ?_
    exact mul_le_mul (ex _ (by linarith) (by linarith)) d5 dist_nonneg (exp_pos _).le
  have g : flow F (((j + 1 : ℕ) : ℝ) * h) z = flow F (h / 2) (flow F (j * h) (flow F (h / 2) z)) := by
    rw [← flow_add lF, ← flow_add lF]; congr 1; push_cast; ring
  rw [g]
  refine (dist_triangle _ (flow F (h / 2) a) _).trans ((add_le_add (h₂ h h0 h1 a na) d6).trans ?_)
  exact le_of_eq (by ring)

/-- `lem:flow-limit`, second order: for `L ∈ C³` and the field `c s` of the sampler, `k ≤ K` DKD or KDK
steps of arc `h = S/K ≤ 1` differ from the flow at arc `k h` by at most `C h²`, uniformly for
`|x₀| ≤ R`. -/
theorem rate_target {L : E → ℝ} (hL : ContDiff ℝ 3 L) (R : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ z : Phase E, ‖z.1‖ ≤ R → ∀ k ≤ K,
      dist (run (fun _ : Unit => FlowOmega.fld L) (moves (DKD (S / K)) fun _ : Fin k => ()) z)
          (flow (FlowOmega.fld L) (k * (S / K)) z) ≤ C * (S / K) ^ 2 ∧
        dist (run (fun _ : Unit => FlowOmega.fld L) (moves (KDK (S / K)) fun _ : Fin k => ()) z)
          (flow (FlowOmega.fld L) (k * (S / K)) z) ≤ C * (S / K) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := dkd_rate (FlowOmega.contDiff_fld hL) R hS
  obtain ⟨C', C0', hC'⟩ := kdk_rate (FlowOmega.contDiff_fld hL) R hS
  refine ⟨max C C', le_max_of_le_left C0, fun K K0 hK z hz k hk => ?_⟩
  rw [(run_moves _ k z).1, (run_moves _ k z).1, DKD_scale, KDK_scale]
  have p : 0 ≤ (S / K) ^ 2 := sq_nonneg _
  exact ⟨(hC K K0 hK z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p),
    (hC' K K0 hK z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) p)⟩

end RTS.FlowRate
