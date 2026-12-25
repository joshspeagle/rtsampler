import RTS.Collapse.LimitProcess.NoisyChainSemigroup
import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.Flow.StepsToFlow
import RTS.Bias.Shadow.RayTracerFlows
import RTS.Bias.AveragedStep.KickRapidityVector
import RTS.Bias.AveragedStep.GaussianSecondDifferences

/-!
# A kick that preserves the uniform law (tool for `thm:aniso`(iii))

The exact kick along a random vector `w` with a law symmetric under `w ↦ -w`, accepted with probability `min(1, Z_w(u)^{-(D-1)})`,
preserves the uniform law on the sphere (`balance`). Its mean displacement is `Q_{D/2}(u; w)` up to third order (`mean_acc`),
the second-order term of a kick of shear `D/2`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoMetro

open Sampler AnisoKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The acceptance probability of the kick `w` at `u`. -/
noncomputable def acc (w : E) (u : Dir E) : ℝ := min 1 (exp (-(cod E * log (ZK w u))))

theorem acc_nn (w : E) (u : Dir E) : 0 ≤ acc w u := le_min zero_le_one (exp_pos _).le

theorem acc_le (w : E) (u : Dir E) : acc w u ≤ 1 := min_le_left _ _

theorem measurable_acc : Measurable fun p : E × Dir E => acc p.1 p.2 := by
  unfold acc
  exact measurable_const.min ((measurable_ZK.log.const_mul _).neg.exp)

/-- Reversal of an accepted kick. -/
theorem swap (w : E) {g : Dir E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, ENNReal.ofReal (acc w u) * g (KK w u) ∂unif E = ∫⁻ u, ENNReal.ofReal (acc (-w) u) * g u ∂unif E := by
  have m1 : Measurable fun v : Dir E => ENNReal.ofReal (acc (-w) v) * g v :=
    (measurable_acc.comp measurable_prodMk_left).ennreal_ofReal.mul hg
  rw [← lintegral_KK w m1]
  refine lintegral_congr fun u => ?_
  have e : acc (-w) (KK w u) * exp (-(cod E * log (ZK w u))) = acc w u := by
    unfold acc
    rw [ShadowDensity.ZK_neg_cancel, log_inv, min_mul_of_nonneg _ _ (exp_pos _).le, one_mul, ← exp_add]
    have e1 : -((cod E : ℝ) * -log (ZK w u)) + -(cod E * log (ZK w u)) = 0 := by ring
    rw [e1, exp_zero, min_comm]
  rw [← e, ENNReal.ofReal_mul (acc_nn _ _)]
  ring

/-- The kick along `w`, accepted if `t ≤ acc w u`. -/
noncomputable def akick (w : E) (u : Dir E) (t : ℝ) : Dir E := open Classical in if t ≤ acc w u then KK w u else u

/-- The uniform law on `[0, 1]`. -/
noncomputable def u01 : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure u01 := ⟨by unfold u01; simp⟩

theorem measurable_akick : Measurable fun p : (E × Dir E) × ℝ => akick p.1.1 p.1.2 p.2 := by
  unfold akick
  exact Measurable.ite (measurableSet_le measurable_snd (measurable_acc.comp measurable_fst))
    (measurable_KK.comp measurable_fst) (measurable_snd.comp measurable_fst)

/-- Average over the acceptance variable. -/
theorem lint_akick (g : Dir E → ℝ≥0∞) (w : E) (u : Dir E) :
    ∫⁻ t, g (akick w u t) ∂u01 = ENNReal.ofReal (acc w u) * g (KK w u) + ENNReal.ofReal (1 - acc w u) * g u := by
  have a0 := acc_nn w u
  have a1 := acc_le w u
  have e : (fun t => g (akick w u t)) = fun t => (Set.Iic (acc w u)).indicator (fun _ => g (KK w u)) t +
      (Set.Ioi (acc w u)).indicator (fun _ => g u) t := by
    funext t
    unfold akick
    by_cases ht : t ≤ acc w u
    · simp [ht]
    · simp [ht, not_le.mp ht]
  have v1 : u01 (Set.Iic (acc w u)) = ENNReal.ofReal (acc w u) := by
    unfold u01
    rw [Measure.restrict_apply measurableSet_Iic]
    have : Set.Iic (acc w u) ∩ Set.Icc 0 1 = Set.Icc 0 (acc w u) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans a1⟩
    rw [this, Real.volume_Icc, sub_zero]
  have v2 : u01 (Set.Ioi (acc w u)) = ENNReal.ofReal (1 - acc w u) := by
    unfold u01
    rw [Measure.restrict_apply measurableSet_Ioi]
    have : Set.Ioi (acc w u) ∩ Set.Icc 0 1 = Set.Ioc (acc w u) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, a0.trans h1.le, h2⟩
    rw [this, Real.volume_Ioc]
  rw [e, lintegral_add_left (measurable_const.indicator measurableSet_Iic), lintegral_indicator_const measurableSet_Iic,
    lintegral_indicator_const measurableSet_Ioi, v1, v2]
  ring

/-- The averaging argument with abstract acceptance function `a` and transported function `G`. -/
theorem balance_aux {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {a : E → α → ℝ≥0∞} {G : E → α → ℝ≥0∞} {g : α → ℝ≥0∞}
    (ma : Measurable fun p : α × E => a p.2 p.1) (mG : Measurable fun p : α × E => G p.2 p.1) (hg : Measurable g)
    (a1 : ∀ ζ u, a ζ u ≤ 1) (sw : ∀ ζ, ∫⁻ u, a ζ u * G ζ u ∂μ = ∫⁻ u, a (-ζ) u * g u ∂μ) :
    ∫⁻ u, ∫⁻ ζ, (a ζ u * G ζ u + (1 - a ζ u) * g u) ∂stdGaussian E ∂μ = ∫⁻ u, g u ∂μ := by
  have m1 : Measurable fun p : α × E => a p.2 p.1 * G p.2 p.1 := ma.mul mG
  have m2 : Measurable fun p : α × E => (1 - a p.2 p.1) * g p.1 := (measurable_const.sub ma).mul (hg.comp measurable_fst)
  have m3 : Measurable fun p : α × E => a p.2 p.1 * g p.1 := ma.mul (hg.comp measurable_fst)
  rw [lintegral_lintegral_swap (f := fun u ζ => a ζ u * G ζ u + (1 - a ζ u) * g u) (m1.add m2).aemeasurable]
  have m4 : Measurable fun ζ : E => ∫⁻ u, a ζ u * g u ∂μ := m3.lintegral_prod_left'
  have m5 : Measurable fun ζ : E => ∫⁻ u, a (-ζ) u * g u ∂μ := m4.comp measurable_neg
  have e1 : ∀ ζ : E, ∫⁻ u, (a ζ u * G ζ u + (1 - a ζ u) * g u) ∂μ =
      ∫⁻ u, a (-ζ) u * g u ∂μ + ∫⁻ u, (1 - a ζ u) * g u ∂μ := fun ζ => by
    have h1 : Measurable fun u => a ζ u * G ζ u := m1.comp measurable_prodMk_right
    rw [lintegral_add_left h1, sw ζ]
  have e2 : ∫⁻ ζ : E, ∫⁻ u, a (-ζ) u * g u ∂μ ∂stdGaussian E = ∫⁻ ζ : E, ∫⁻ u, a ζ u * g u ∂μ ∂stdGaussian E := by
    conv_rhs => rw [← AvgGauss.map_neg (E := E)]
    rw [lintegral_map m4 measurable_neg]
  have e3 : ∀ ζ : E, ∫⁻ u, a ζ u * g u ∂μ + ∫⁻ u, (1 - a ζ u) * g u ∂μ = ∫⁻ u, g u ∂μ := fun ζ => by
    have h1 : Measurable fun u => a ζ u * g u := m3.comp measurable_prodMk_right
    rw [← lintegral_add_left h1]
    refine lintegral_congr fun u => ?_
    rw [← add_mul, add_tsub_cancel_of_le (a1 ζ u), one_mul]
  simp only [e1]
  rw [lintegral_add_left m5, e2, ← lintegral_add_left m4]
  simp only [e3, lintegral_const, measure_univ, mul_one]

theorem lint_akick' (g : Dir E → ℝ≥0∞) (w : E) (u : Dir E) :
    ∫⁻ t, g (akick w u t) ∂u01 = ENNReal.ofReal (acc w u) * g (KK w u) + (1 - ENNReal.ofReal (acc w u)) * g u := by
  rw [lint_akick, ENNReal.ofReal_sub _ (acc_nn _ _), ENNReal.ofReal_one]

/-- **The accepted kick along `M ζ` with a Gaussian vector `ζ` preserves the uniform law.** -/
theorem balance (M : E →L[ℝ] E) [Nontrivial E] {g : Dir E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, ∫⁻ ζ, ∫⁻ t, g (akick (M ζ) u t) ∂u01 ∂stdGaussian E ∂unif E = ∫⁻ u, g u ∂unif E := by
  have mM : Measurable fun p : Dir E × E => (M p.2, p.1) := (M.continuous.measurable.comp measurable_snd).prodMk measurable_fst
  have k1 : Measurable fun p : Dir E × E => ENNReal.ofReal (acc (M p.2) p.1) := (measurable_acc.comp mM).ennreal_ofReal
  have k0 : Measurable fun p : Dir E × E => KK (M p.2) p.1 := by
    have h := (measurable_KK (E := E)).comp mM
    simpa only [Function.comp_def] using h
  have k2 : Measurable fun p : Dir E × E => g (KK (M p.2) p.1) := hg.comp k0
  have k3 : ∀ (ζ : E) (u : Dir E), ENNReal.ofReal (acc (M ζ) u) ≤ 1 := fun ζ u => ENNReal.ofReal_le_one.mpr (acc_le _ _)
  have k4 : ∀ ζ : E, ∫⁻ u, ENNReal.ofReal (acc (M ζ) u) * g (KK (M ζ) u) ∂unif E =
      ∫⁻ u, ENNReal.ofReal (acc (M (-ζ)) u) * g u ∂unif E := fun ζ => by
    have h1 := swap (M ζ) hg
    have h2 : M (-ζ) = -(M ζ) := M.map_neg ζ
    rw [h1, h2]
  simp only [lint_akick']
  exact balance_aux (μ := unif E) (a := fun ζ u => ENNReal.ofReal (acc (M ζ) u)) (G := fun ζ u => g (KK (M ζ) u)) (g := g)
    k1 k2 hg k3 k4

/-! ### Local expansions -/

theorem exp_min (y : ℝ) : |min 1 (exp (-y)) - (1 - max y 0)| ≤ y ^ 2 / 2 := by
  rcases le_total 0 y with h | h
  · rw [max_eq_left h, min_eq_right (exp_le_one_iff.mpr (by linarith))]
    have h1 := one_sub_le_exp_neg y
    have h2 : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
      have h3 := quadratic_le_exp_of_nonneg h
      rw [exp_neg]
      refine (inv_anti₀ (by positivity) h3).trans ?_
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [sq_nonneg (y ^ 2)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  · rw [max_eq_right h, min_eq_left (one_le_exp (by linarith))]
    simp only [sub_zero, sub_self, abs_zero]; positivity

theorem acc_near (w : E) (u : Dir E) :
    |acc w u - (1 - cod E * max ⟪(u : E), w⟫ 0)| ≤ ((cod E : ℝ) ^ 2 / 2 + cod E) * ‖w‖ ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = cod E := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ Nat.cast_nonneg _
  have h1 := (FlowSteps.kick_est w u).2.2
  have h2 := AvgKick.abs_log_ZK w u
  have h3 := exp_min (p * log (ZK w u))
  have e1 : max (p * log (ZK w u)) 0 = p * max (log (ZK w u)) 0 := by
    rw [mul_max_of_nonneg _ _ p0, mul_zero]
  have h4 : |max (log (ZK w u)) 0 - max ⟪(u : E), w⟫ 0| ≤ ‖w‖ ^ 2 := by
    rw [real_inner_comm] at h1
    exact (abs_max_sub_max_le_abs _ _ _).trans h1
  have h5 : (log (ZK w u)) ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h2).1]) (abs_le.mp h2).2
  unfold acc
  rw [← hp]
  rw [e1] at h3
  have e2 : min 1 (exp (-(p * log (ZK w u)))) - (1 - p * max ⟪(u : E), w⟫ 0) =
      (min 1 (exp (-(p * log (ZK w u)))) - (1 - p * max (log (ZK w u)) 0)) -
        p * (max (log (ZK w u)) 0 - max ⟪(u : E), w⟫ 0) := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg p0]
  have h6 : (p * log (ZK w u)) ^ 2 / 2 ≤ p ^ 2 / 2 * ‖w‖ ^ 2 := by
    have : 0 ≤ p ^ 2 / 2 := by positivity
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left h4 p0
  linarith

theorem one_sub_acc (w : E) (u : Dir E) : 1 - acc w u ≤ cod E * ‖w‖ := by
  have p0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  have h2 := (le_abs_self _).trans (AvgKick.abs_log_ZK w u)
  have h3 := one_sub_le_exp_neg (cod E * log (ZK w u))
  have h4 : (cod E : ℝ) * log (ZK w u) ≤ cod E * ‖w‖ := by gcongr
  unfold acc
  rcases min_choice 1 (exp (-(cod E * log (ZK w u)))) with h | h <;> rw [h]
  · rw [sub_self]; positivity
  · linarith

/-- The two kicks `± w` together move the direction by `2 Q_{D/2}(u; w)` up to third order. -/
theorem acc_pair : ∃ C, 0 ≤ C ∧ ∀ (w : E) (u : Dir E),
    ‖acc w u • ((KK w u : E) - u) + acc (-w) u • ((KK (-w) u : E) - u) -
      (2 : ℝ) • quad (((cod E : ℝ) + 1) / 2) (u : E) w‖ ≤ C * ‖w‖ ^ 3 := by
  obtain ⟨C, C0, hC⟩ := shear_KK (E := E)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = cod E := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ Nat.cast_nonneg _
  refine ⟨2 * (p ^ 2 / 2 + p) + 2 * p + 2 * C, by positivity, fun w u => ?_⟩
  rw [← hp]
  have hu := norm_dir u
  have n0 := norm_nonneg w
  obtain ⟨E₁, hE₁⟩ : ∃ e, e = (KK w u : E) - u - proj (u : E) w - quad (1 / 2) (u : E) w := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ e, e = (KK (-w) u : E) - u - proj (u : E) (-w) - quad (1 / 2) (u : E) (-w) := ⟨_, rfl⟩
  have b1 : ‖E₁‖ ≤ C * ‖w‖ ^ 3 := hE₁ ▸ hC w u
  have b2 : ‖E₂‖ ≤ C * ‖w‖ ^ 3 := by have := hC (-w) u; rw [norm_neg] at this; exact hE₂ ▸ this
  have pn : proj (u : E) (-w) = -proj (u : E) w := by rw [← neg_one_smul ℝ w, proj_smul]; module
  have qn : quad (1 / 2) (u : E) (-w) = quad (1 / 2) (u : E) w := by
    rw [← neg_one_smul ℝ w, quad_smul]; norm_num
  have k1 : (KK w u : E) - u = proj (u : E) w + quad (1 / 2) (u : E) w + E₁ := by rw [hE₁]; abel
  have k2 : (KK (-w) u : E) - u = -proj (u : E) w + quad (1 / 2) (u : E) w + E₂ := by rw [hE₂, pn, qn]; abel
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ⟪(u : E), w⟫ := ⟨_, rfl⟩
  have q2 : (2 : ℝ) • quad ((p + 1) / 2) (u : E) w = (2 : ℝ) • quad (1 / 2) (u : E) w - (p * b) • proj (u : E) w := by
    unfold quad; rw [← hb]; module
  have a1 := acc_near w u
  have a2 := acc_near (-w) u
  rw [← hp, ← hb] at a1
  rw [← hp, inner_neg_right, ← hb, norm_neg] at a2
  have a3 : |acc w u - acc (-w) u + p * b| ≤ 2 * (p ^ 2 / 2 + p) * ‖w‖ ^ 2 := by
    have e : acc w u - acc (-w) u + p * b = (acc w u - (1 - p * max b 0)) - (acc (-w) u - (1 - p * max (-b) 0)) := by
      have : max b 0 - max (-b) 0 = b := by
        rcases le_total 0 b with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      linear_combination -p * this
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  have a4 : |(acc w u - 1) + (acc (-w) u - 1)| ≤ 2 * p * ‖w‖ := by
    have c1 := one_sub_acc w u
    have c2 := one_sub_acc (-w) u
    rw [← hp] at c1 c2
    rw [norm_neg] at c2
    rw [abs_le]
    constructor <;> linarith [acc_le w u, acc_le (-w) u, mul_nonneg p0 n0]
  have nP : ‖proj (u : E) w‖ ≤ ‖w‖ := norm_proj_le hu w
  have nQ : ‖quad (1 / 2) (u : E) w‖ ≤ ‖w‖ ^ 2 := by
    have := norm_quad_le (1 / 2) hu w
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith
  have dec : acc w u • ((KK w u : E) - u) + acc (-w) u • ((KK (-w) u : E) - u) - (2 : ℝ) • quad ((p + 1) / 2) (u : E) w =
      (acc w u - acc (-w) u + p * b) • proj (u : E) w + ((acc w u - 1) + (acc (-w) u - 1)) • quad (1 / 2) (u : E) w +
        (acc w u • E₁ + acc (-w) u • E₂) := by
    rw [k1, k2, q2]; module
  rw [dec]
  have t1 : ‖(acc w u - acc (-w) u + p * b) • proj (u : E) w‖ ≤ 2 * (p ^ 2 / 2 + p) * ‖w‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 2 * (p ^ 2 / 2 + p) * ‖w‖ ^ 2 * ‖w‖ := by gcongr
      _ = _ := by ring
  have t2 : ‖((acc w u - 1) + (acc (-w) u - 1)) • quad (1 / 2) (u : E) w‖ ≤ 2 * p * ‖w‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 2 * p * ‖w‖ * ‖w‖ ^ 2 := by gcongr
      _ = _ := by ring
  have t3 : ∀ (w' : E) (e : E), ‖e‖ ≤ C * ‖w‖ ^ 3 → ‖acc w' u • e‖ ≤ C * ‖w‖ ^ 3 := fun w' e he => by
    rw [norm_smul, Real.norm_of_nonneg (acc_nn _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (acc_le _ _)).trans he
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
    ((norm_add_le _ _).trans (add_le_add (t3 w E₁ b1) (t3 (-w) E₂ b2)))).trans (le_of_eq ?_))
  ring

/-! ### Averages of an accepted kick -/

theorem int_ite {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (X Y : F) :
    Integrable (fun t : ℝ => if t ≤ a then X else Y) u01 ∧ ∫ t, (if t ≤ a then X else Y) ∂u01 = a • X + (1 - a) • Y := by
  have e : (fun t : ℝ => if t ≤ a then X else Y) = fun t => (Set.Iic a).indicator (fun _ => X) t + (Set.Ioi a).indicator (fun _ => Y) t := by
    funext t
    by_cases ht : t ≤ a
    · simp [ht]
    · simp [ht, not_le.mp ht]
  have v1 : u01.real (Set.Iic a) = a := by
    have : Set.Iic a ∩ Set.Icc 0 1 = Set.Icc 0 a := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans a1⟩
    unfold u01
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, this, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal a0]
  have v2 : u01.real (Set.Ioi a) = 1 - a := by
    have : Set.Ioi a ∩ Set.Icc 0 1 = Set.Ioc a 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, a0.trans h1.le, h2⟩
    unfold u01
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioi, this, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  have i1 : Integrable ((Set.Iic a).indicator fun _ : ℝ => X) u01 := (integrable_const X).indicator measurableSet_Iic
  have i2 : Integrable ((Set.Ioi a).indicator fun _ : ℝ => Y) u01 := (integrable_const Y).indicator measurableSet_Ioi
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_indicator_const _ measurableSet_Iic, integral_indicator_const _ measurableSet_Ioi, v1, v2]

/-- The displacement of the direction under an accepted kick. -/
theorem disp_eq (w : E) (u : Dir E) (t : ℝ) : (akick w u t : E) - u = if t ≤ acc w u then (KK w u : E) - u else 0 := by
  unfold akick
  split_ifs <;> simp

theorem mean_t (w : E) (u : Dir E) : ∫ t, ((akick w u t : E) - u) ∂u01 = acc w u • ((KK w u : E) - u) := by
  simp only [disp_eq]
  rw [(int_ite (acc_nn w u) (acc_le w u) _ _).2, smul_zero, add_zero]

/-- Mean square distance to the first-order term. -/
theorem sq_t (w : E) (u : Dir E) : ∀ t, ‖(akick w u t : E) - u - proj (u : E) w‖ ^ 2 ≤ 8 * ‖w‖ ^ 4 + 2 * (if t ≤ acc w u then 0 else ‖w‖ ^ 2) := by
  intro t
  have h1 := (FlowSteps.kick_est w u).1
  have h2 : ‖(KK w u : E) - u - proj (u : E) w‖ ≤ 2 * ‖w‖ ^ 2 := (FlowSteps.kick_est w u).2.1
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [disp_eq]
  split_ifs
  · nlinarith [sq_nonneg (‖w‖ ^ 2)]
  · have n1 := norm_proj_le (norm_dir u) w
    have n2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    rw [zero_sub, norm_neg]
    nlinarith [sq_nonneg (‖w‖ ^ 2)]

theorem sq_mean (w : E) (u : Dir E) :
    ∫ t, (8 * ‖w‖ ^ 4 + 2 * (if t ≤ acc w u then 0 else ‖w‖ ^ 2)) ∂u01 ≤ 8 * ‖w‖ ^ 4 + 2 * cod E * ‖w‖ ^ 3 := by
  obtain ⟨i1, e1⟩ := int_ite (acc_nn w u) (acc_le w u) (0 : ℝ) (‖w‖ ^ 2)
  rw [integral_add (integrable_const _) (i1.const_mul 2), integral_const, probReal_univ, one_smul, integral_const_mul, e1, smul_zero,
    zero_add, smul_eq_mul]
  have h1 := one_sub_acc w u
  have h2 : (1 - acc w u) * ‖w‖ ^ 2 ≤ cod E * ‖w‖ * ‖w‖ ^ 2 := by gcongr
  nlinarith

end RTS.AnisoMetro
