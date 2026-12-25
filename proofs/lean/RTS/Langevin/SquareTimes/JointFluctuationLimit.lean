import RTS.Langevin.SquareTimes.JointFluctuationStep

/-!
# The linear recursion of the four fluctuations (ray tracer paper, online appendix, lemma on the linear recursion, part (i))

* `normal_small`: the unit normal to `u` in the plane of `X` and `u` is asymptotically orthogonal to the fixed vector `e`.
* `step_small`: for starts with bounded fluctuations `y(s₁) = J_h y(s) + noise + o(1)` in probability.
* `noise_limit`: the characteristic function of `noise` tends to that of `N(0, N_h)`.
* `sequence_limit`: `y(s₁) - J_h y(s)` converges to `N(0, N_h)` in distribution along sequences of chains and starts.
* `one_step`: the convergence is uniform over the chains of large dimension, the unit vectors `e` and the starts with `|y(s)| ≤ C`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace RTS.JointFluctuationLimit

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordNoise LimitLinear CoordStep CoordMoment CoordProb RadiusKick
  RadiusNormal RadiusOsc RadiusOscLaw RadiusProcess JointFluctuationNoise JointFluctuationStep

section seq

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ} {s : ∀ i, E i × Dir (E i)} {e : ∀ i, E i} {h σ T R C : ℝ}

omit [∀ i, FiniteDimensional ℝ (E i)] [∀ i, BorelSpace (E i)] in
/-- **The unit normal is asymptotically orthogonal to `e`**, because `e·X` and `u·X` vanish and `|X|²` tends to `R > 0`. -/
theorem normal_small {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {n : ∀ i, E i × Dir (E i) → E i}
    (hn : Nor E n) (he : ∀ i, ‖e i‖ = 1) (hR : 0 < R) (hd : ∀ i, 0 < d i) (dim : Tendsto d atTop atTop) {S : ∀ i, Ω i → E i × Dir (E i)}
    (tR : Tight atTop P fun i ω => zR (d i) R (S i ω)) (tQ : Tight atTop P fun i ω => zQ (d i) (S i ω))
    (tX : Tight atTop P fun i ω => d i * ⟪e i, (S i ω).1⟫) : Small atTop P fun i ω => ⟪e i, n i (S i ω)⟫ := by
  have i0 : Small atTop P fun i _ => (d i)⁻¹ := small_det (tendsto_inv_atTop_zero.comp dim)
  have unit1 : ∀ (i) (v : E i), ‖v‖ = 1 → |⟪e i, v⟫| ≤ 1 := fun i v hv => by
    have := abs_real_inner_le_norm (e i) v
    rwa [he, hv, one_mul] at this
  obtain ⟨m, hm⟩ : ∃ m : ∀ i, Ω i → ℝ, m = fun i ω => ‖(S i ω).1‖ ^ 2 - ⟪(S i ω).1, ((S i ω).2 : E i)⟫ ^ 2 := ⟨_, rfl⟩
  have tZ := tQ.mul_small i0
  have sm : Small atTop P fun i ω => m i ω - R := by
    refine ((tR.mul_small i0).sub (tZ.mul_tight tZ.tight)).of_le (.of_forall fun i ω => le_of_eq ?_)
    have := (hd i).ne'
    congr 1
    rw [hm]; simp only [zR, zQ]; field_simp; ring
  have ss : Small atTop P fun i ω => √(m i ω) - √R := sm.cont (g := fun x => √x) continuous_sqrt.continuousAt
  have sp : Small atTop P fun i ω => √(m i ω) * ⟪e i, n i (S i ω)⟫ := by
    have b : Tight atTop P fun i ω => ⟪e i, ((S i ω).2 : E i)⟫ := tight_bdd (C := 1) (.of_forall fun i ω => unit1 i _ (unit_dir _))
    refine ((tX.mul_small i0).sub (tZ.mul_tight b)).of_le (.of_forall fun i ω => le_of_eq ?_)
    have D : ⟪e i, (S i ω).1⟫ = ⟪(S i ω).1, ((S i ω).2 : E i)⟫ * ⟪e i, ((S i ω).2 : E i)⟫ + √(m i ω) * ⟪e i, n i (S i ω)⟫ := by
      conv_lhs => rw [hn.dec i (S i ω)]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hm]
    have d0 := (hd i).ne'
    congr 1
    have e1 : d i * ⟪e i, (S i ω).1⟫ * (d i)⁻¹ = ⟪e i, (S i ω).1⟫ := by field_simp
    have e2 : zQ (d i) (S i ω) * (d i)⁻¹ = ⟪(S i ω).1, ((S i ω).2 : E i)⟫ := by rw [zQ]; field_simp
    rw [e1, e2]; linarith
  have b2 : Tight atTop P fun i ω => ⟪e i, n i (S i ω)⟫ := tight_bdd (C := 1) (.of_forall fun i ω => unit1 i _ (hn.one _ _))
  refine ((sp.sub (ss.mul_tight b2)).const_mul (√R)⁻¹).of_le (.of_forall fun i ω => le_of_eq ?_)
  have := (sqrt_pos.mpr hR).ne'
  congr 1; field_simp; ring

/-- The component along `e` of the position after the turn is tight. -/
theorem position_tight (H : Starts h σ T R C E d κ ν s e) :
    Tight atTop (fun i => NL (E i)) fun i ω => d i * ⟪e i, (ks h σ (d i) (κ i) (s i) ω.1).1⟫ := by
  obtain ⟨t1, t2⟩ := H.inputs
  have r : Small atTop (fun i => NL (E i)) fun i ω => (co (d i) (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) -
      (M h σ T R *ᵥ co (d i) (e i) (s i) + N h σ T R 1 *ᵥ ![⟪e i, ω.1⟫, ⟪e i, ω.2⟫])) 0 :=
    (coord_small H).of_le (.of_forall fun i ω => norm_le_pi_norm _ 0)
  have b0 : Tight atTop (fun i => NL (E i)) fun i (_ : E i × E i) => co (d i) (e i) (s i) 0 :=
    tight_bdd (C := C) (.of_forall fun i _ => H.comp i (0, 1))
  have b1 : Tight atTop (fun i => NL (E i)) fun i (_ : E i × E i) => co (d i) (e i) (s i) 1 :=
    tight_bdd (C := C) (.of_forall fun i _ => H.comp i (1, 1))
  refine ((r.tight.add ((b0.const_mul (M h σ T R 0 0)).add (b1.const_mul (M h σ T R 0 1)))).add
    ((t1.const_mul (N h σ T R 1 0 0)).add (t2.const_mul (N h σ T R 1 0 1)))).of_le (.of_forall fun i ω => le_of_eq ?_)
  congr 1
  change co (d i) (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) 0 = _
  simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- **One step to leading order**, for all four numbers together. -/
theorem step_small (H : Starts h σ T R C E d κ ν s e) {n : ∀ i, E i × Dir (E i) → E i} (hn : Nor E n) :
    Small atTop (fun i => NL (E i)) fun i ω =>
      (fluct (d i) R (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) - WithLp.toLp 2 (Jh h σ T R *ᵥ (fluct (d i) R (e i) (s i)).ofLp)) -
        noise h σ T R (d i) (e i) ((s i).2 : E i) (n i (s i)) (n i (ks h σ (d i) (κ i) (s i) ω.1)) ω := by
  have k1 := at_start (kick_small H.reg hn)
  have k2 := at_start (refresh_small H.reg hn)
  have r1 : Small atTop (fun i => NL (E i)) fun i ω => zQ (d i) (ks h σ (d i) (κ i) (s i) ω.1) -
      (cR h σ R * zR (d i) R (s i) + cQ h σ R * zQ (d i) (s i) + om h σ R (d i) ((s i).2 : E i) (n i (s i)) ω.1) := k1
  have r2 : Small atTop (fun i => NL (E i)) fun i ω => zQ (d i) (step h σ (d i) (κ i) (ν i) (s i) ω) -
      rf T * (zQ (d i) (ks h σ (d i) (κ i) (s i) ω.1) + √T * √R * ⟪ω.2, n i (ks h σ (d i) (κ i) (s i) ω.1)⟫) := k2
  have r3 : ∀ a, Small atTop (fun i => NL (E i)) fun i ω => (co (d i) (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) -
      (M h σ T R *ᵥ co (d i) (e i) (s i) + N h σ T R 1 *ᵥ ![⟪e i, ω.1⟫, ⟪e i, ω.2⟫])) a := fun a =>
    (coord_small H).of_le (.of_forall fun i ω => norm_le_pi_norm _ a)
  refine ((((small_norm.mpr (r1.const_mul (h / 2))).add (small_norm.mpr (r2.add (r1.const_mul (rf T))))).add
    (small_norm.mpr (r3 0))).add (small_norm.mpr (r3 1))).of_le (.of_forall fun i ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (norm_le_four _).trans (le_of_eq ?_)
  obtain ⟨j0, j1⟩ := Jh_radius h σ T R (fluct (d i) R (e i) (s i)).ofLp
  have j2 := Jh_coordinate h σ T R (fluct (d i) R (e i) (s i)).ofLp
  have kr := kick_rad h σ (d i) (κ i) R (s i) ω.1
  simp only [PiLp.sub_apply, norm_eq_abs]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        change zR (d i) R (ks h σ (d i) (κ i) (s i) ω.1) / 2 - (Jh h σ T R *ᵥ (fluct (d i) R (e i) (s i)).ofLp) (0, 0) -
          h / 2 * om h σ R (d i) ((s i).2 : E i) (n i (s i)) ω.1 = _
        rw [j0, kr]
        change _ - ((1 + h * cR h σ R) * (zR (d i) R (s i) / 2) + (h + h * cQ h σ R) / 2 * zQ (d i) (s i)) - _ = _
        ring
      · congr 1
        change zQ (d i) (step h σ (d i) (κ i) (ν i) (s i) ω) - (Jh h σ T R *ᵥ (fluct (d i) R (e i) (s i)).ofLp) (1, 0) -
          (rf T * om h σ R (d i) ((s i).2 : E i) (n i (s i)) ω.1 + rf T * (√T * √R * ⟪ω.2, n i (ks h σ (d i) (κ i) (s i) ω.1)⟫)) = _
        rw [j1]
        change _ - (2 * (rf T * cR h σ R) * (zR (d i) R (s i) / 2) + rf T * cQ h σ R * zQ (d i) (s i)) - _ = _
        ring
    · congr 1
      change co (d i) (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) 0 - (Jh h σ T R *ᵥ (fluct (d i) R (e i) (s i)).ofLp) (0, 1) -
        (N h σ T R 1 *ᵥ ![⟪e i, ω.1⟫, ⟪e i, ω.2⟫]) 0 = _
      rw [j2]
      change _ - (M h σ T R *ᵥ co (d i) (e i) (s i)) 0 - _ = _
      rw [Pi.sub_apply, Pi.add_apply]; ring
  · congr 1
    change co (d i) (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) 1 - (Jh h σ T R *ᵥ (fluct (d i) R (e i) (s i)).ofLp) (1, 1) -
      (N h σ T R 1 *ᵥ ![⟪e i, ω.1⟫, ⟪e i, ω.2⟫]) 1 = _
    rw [j2]
    change _ - (M h σ T R *ᵥ co (d i) (e i) (s i)) 1 - _ = _
    rw [Pi.sub_apply, Pi.add_apply]; ring

/-- **The noise in high dimension.** Its characteristic function tends to that of `N(0, N_h)`. -/
theorem noise_limit (H : Starts h σ T R C E d κ ν s e) {n : ∀ i, E i × Dir (E i) → E i} (hn : Nor E n) (x : R4) :
    Tendsto (fun i => ∫ ω, ch x (noise h σ T R (d i) (e i) ((s i).2 : E i) (n i (s i)) (n i (ks h σ (d i) (κ i) (s i) ω.1)) ω) ∂NL (E i))
      atTop (𝓝 (charFun (multivariateGaussian 0 (Nh h σ T R)) x)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = N h σ T R 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = x (0, 0) * (h / 2) + x (1, 0) * rf T := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = x (0, 1) * K 0 0 + x (1, 1) * K 1 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = x (1, 0) * (rf T * (√T * √R)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = x (0, 1) * K 0 1 + x (1, 1) * K 1 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = A * ct h σ R := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ∀ i, E i, w = fun i => (A * ca h σ R) • ((s i).2 : E i) + (A * cb h σ R) • n i (s i) + B • e i := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ∀ i, E i → E i, m = fun i ζ => n i (ks h σ (d i) (κ i) (s i) ζ) := ⟨_, rfl⟩
  have mm : ∀ i, Measurable (m i) := fun i => by
    rw [hm]; exact (hn.meas i).comp ((ks_meas h σ (d i) (κ i)).comp measurable_prodMk_left)
  have m1 : ∀ i ζ, ‖m i ζ‖ = 1 := fun i ζ => by rw [hm]; exact hn.one _ _
  have me : ∀ i (ζ : E i), n i (ks h σ (d i) (κ i) (s i) ζ) = m i ζ := fun i ζ => by rw [hm]
  simp only [me]
  -- the exponent is a sum of a function of `ζ` and a linear function of `ξ`
  have ex : ∀ i (ζ ξ : E i), ⟪noise h σ T R (d i) (e i) ((s i).2 : E i) (n i (s i)) (m i ζ) (ζ, ξ), x⟫ =
      (⟪ζ, w i⟫ + c * (‖ζ‖ ^ 2 / d i - d i)) + ⟪ξ, G • m i ζ + F • e i⟫ := fun i ζ ξ => by
    rw [inner_four]
    change h / 2 * om h σ R (d i) ((s i).2 : E i) (n i (s i)) ζ * x (0, 0) +
      (rf T * om h σ R (d i) ((s i).2 : E i) (n i (s i)) ζ + rf T * (√T * √R * ⟪ξ, m i ζ⟫)) * x (1, 0) +
      (N h σ T R 1 *ᵥ ![⟪e i, ζ⟫, ⟪e i, ξ⟫]) 0 * x (0, 1) + (N h σ T R 1 *ᵥ ![⟪e i, ζ⟫, ⟪e i, ξ⟫]) 1 * x (1, 1) = _
    rw [← hK, hw]
    simp only [inner_add_right, inner_smul_right, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, om, real_inner_comm ζ (e i), real_inner_comm ξ (e i)]
    rw [hc, hA, hB, hG, hF]; ring
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ∀ i, E i → ℂ, g₁ = fun i ζ =>
    Complex.exp (((⟪ζ, w i⟫ + c * (‖ζ‖ ^ 2 / d i - d i) : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : ∀ i, E i → ℝ, g₂ = fun i ζ => exp (-(‖G • m i ζ + F • e i‖ ^ 2 / 2)) := ⟨_, rfl⟩
  have M1 : ∀ i, Measurable (g₁ i) := fun i => by rw [hg₁]; fun_prop
  have N1 : ∀ i ζ, ‖g₁ i ζ‖ = 1 := fun i ζ => by rw [hg₁]; exact Complex.norm_exp_ofReal_mul_I _
  have M2 : ∀ i, Measurable (g₂ i) := fun i => by
    have := mm i
    rw [hg₂]; fun_prop
  -- the integral over `ξ`
  have in2 : ∀ i, ∫ ω, ch x (noise h σ T R (d i) (e i) ((s i).2 : E i) (n i (s i)) (m i ω.1) ω) ∂NL (E i) =
      ∫ ζ, g₁ i ζ * (g₂ i ζ : ℂ) ∂stdGaussian (E i) := fun i => by
    have mn := ch_meas x (noise_meas h σ T R (d i) (e i) ((s i).2 : E i) (n i (s i)) (mm i))
    rw [NL, integral_prod _ (bdd_int mn fun ω => (ch_norm _ _).le)]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [ch, ex, hg₁, hg₂]
    rw [← cf_second (G • m i ζ + F • e i), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have L : ∀ i ζ, ‖G • m i ζ + F • e i‖ ^ 2 / 2 = (G ^ 2 + F ^ 2) / 2 + G * F * ⟪e i, m i ζ⟫ := fun i ζ => by
    rw [norm_add_sq_real, norm_smul, norm_smul, m1, H.unit, real_inner_smul_left, real_inner_smul_right, real_inner_comm (e i) (m i ζ),
      mul_one, mul_one, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
    ring
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = exp (-((G ^ 2 + F ^ 2) / 2)) := ⟨_, rfl⟩
  have d2 : ∀ i ζ, |g₂ i ζ - Q| ≤ |G * F| * |⟪e i, m i ζ⟫| := fun i ζ => by
    rw [hg₂, hQ]
    refine (exp_neg_lip (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [L, add_sub_cancel_left, abs_mul]
  -- the normal after the turn
  have s1 : Small atTop (fun i => NL (E i)) fun i ω => ⟪e i, m i ω.1⟫ := by
    rw [hm]
    exact normal_small hn H.unit H.R0 H.d0 H.dim (S := fun i (ω : E i × E i) => ks h σ (d i) (κ i) (s i) ω.1)
      (at_start_tight (rad_tight H.reg hn)) (at_start_tight (kick_tight H.reg hn)) (position_tight H)
  have mi : ∀ i, Measurable fun ζ : E i => ⟪e i, m i ζ⟫ := fun i => measurable_const.inner (mm i)
  have bi : ∀ i ζ, |⟪e i, m i ζ⟫| ≤ 1 := fun i ζ => by
    have := abs_real_inner_le_norm (e i) (m i ζ)
    rwa [H.unit, m1, one_mul] at this
  have a1 : Tendsto (fun i => ∫ ζ, |⟪e i, m i ζ⟫| ∂stdGaussian (E i)) atTop (𝓝 0) := by
    refine (mean_small (fun i => (mi i).comp measurable_fst) (fun i ω => bi i ω.1) s1).congr fun i => ?_
    rw [NL]
    have := integral_fun_fst (μ := stdGaussian (E i)) (ν := stdGaussian (E i)) fun ζ : E i => |⟪e i, m i ζ⟫|
    rw [probReal_univ, one_smul] at this
    exact this
  have d1 : Tendsto (fun i => dist ((∫ ζ, g₁ i ζ ∂stdGaussian (E i)) * (Q : ℂ))
      (∫ ω, ch x (noise h σ T R (d i) (e i) ((s i).2 : E i) (n i (s i)) (m i ω.1) ω) ∂NL (E i))) atTop (𝓝 0) := by
    have b : Tendsto (fun i => |G * F| * ∫ ζ, |⟪e i, m i ζ⟫| ∂stdGaussian (E i)) atTop (𝓝 0) := by simpa using a1.const_mul |G * F|
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) b
    have I1 : Integrable (fun ζ => g₁ i ζ * (Q : ℂ)) (stdGaussian (E i)) := (bdd_int (M1 i) fun ζ => (N1 i ζ).le).mul_const _
    have I2 : Integrable (fun ζ => g₁ i ζ * (g₂ i ζ : ℂ)) (stdGaussian (E i)) :=
      bdd_int (C := 1) ((M1 i).mul (Complex.measurable_ofReal.comp (M2 i))) fun ζ => by
        rw [norm_mul, N1, one_mul, Complex.norm_real, norm_eq_abs, hg₂, abs_of_pos (exp_pos _), exp_le_one_iff]
        simp only [Left.neg_nonpos_iff]; positivity
    have I3 : Integrable (fun ζ => |G * F| * |⟪e i, m i ζ⟫|) (stdGaussian (E i)) :=
      (Integrable.of_bound (mi i).abs.aestronglyMeasurable 1 (.of_forall fun ζ => by rw [norm_eq_abs, abs_abs]; exact bi i ζ)).const_mul _
    rw [in2, ← integral_mul_const, dist_eq_norm, ← integral_sub I1 I2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le I3 (.of_forall fun ζ => ?_)
    rw [← mul_sub, norm_mul, N1, one_mul, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, abs_sub_comm]
    exact d2 i ζ
  -- the vector of the noise of the turn
  have wl : Tendsto (fun i => ‖w i‖) atTop (𝓝 √(A ^ 2 * (ca h σ R ^ 2 + cb h σ R ^ 2) + B ^ 2)) := by
    have u0 : Tendsto (fun i => ⟪e i, ((s i).2 : E i)⟫) atTop (𝓝 0) := by
      have b : Tendsto (fun i => C * (d i)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp H.dim).const_mul C
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) b)
      have k : |d i * ⟪e i, ((s i).2 : E i)⟫| ≤ C := H.comp i (1, 1)
      rw [abs_mul, abs_of_pos (H.d0 i)] at k
      rw [norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (H.d0 i)]; linarith
    have n0 : Tendsto (fun i => ⟪e i, n i (s i)⟫) atTop (𝓝 0) := det_small (P := fun i => NL (E i))
      (normal_small hn H.unit H.R0 H.d0 H.dim (S := fun i (_ : E i × E i) => s i)
        (tight_bdd (C := 2 * C) (.of_forall fun i _ => H.radius i)) (tight_bdd (C := C) (.of_forall fun i _ => H.comp i (1, 0)))
        (tight_bdd (C := C) (.of_forall fun i _ => H.comp i (0, 1))))
    have sq : ∀ i, ‖w i‖ = √(A ^ 2 * (ca h σ R ^ 2 + cb h σ R ^ 2) + B ^ 2 + 2 * (A * ca h σ R) * B * ⟪e i, ((s i).2 : E i)⟫ +
        2 * (A * cb h σ R) * B * ⟪e i, n i (s i)⟫) := fun i => by
      rw [← sqrt_sq (norm_nonneg (w i))]
      congr 1
      have pn := hn.perp i (s i)
      simp only [hw]
      rw [norm_add_sq_real, norm_add_sq_real]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, hn.one, H.unit, unit_dir, pn,
        real_inner_comm (e i) ((s i).2 : E i), real_inner_comm (e i) (n i (s i)), norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
      ring
    have k := (continuous_sqrt.tendsto _).comp (((u0.const_mul (2 * (A * ca h σ R) * B)).const_add
      (A ^ 2 * (ca h σ R ^ 2 + cb h σ R ^ 2) + B ^ 2)).add (n0.const_mul (2 * (A * cb h σ R) * B)))
    simp only [mul_zero, add_zero] at k
    exact k.congr fun i => (sq i).symm
  have g1l : Tendsto (fun i => ∫ ζ, g₁ i ζ ∂stdGaussian (E i)) atTop
      (𝓝 ((exp (-((√(A ^ 2 * (ca h σ R ^ 2 + cb h σ R ^ 2) + B ^ 2) ^ 2 + 2 * c ^ 2) / 2)) : ℝ) : ℂ)) := by
    have hD : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop := by
      refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
      simp only [← (H.par _).hD]
      exact (tendsto_pow_atTop two_ne_zero).comp H.dim
    refine (first_limit hD wl c).congr fun i => ?_
    have ds : √(Module.finrank ℝ (E i) : ℝ) = d i := by rw [← (H.par i).hD, sqrt_sq (H.d0 i).le]
    simp only [hg₁]
    rw [cf_first (H.d0 i) (H.par i).hD (by have := (H.par i).h16; omega), ds]
  have fin := (g1l.mul_const (Q : ℂ)).congr_dist d1
  have v : ((exp (-((√(A ^ 2 * (ca h σ R ^ 2 + cb h σ R ^ 2) + B ^ 2) ^ 2 + 2 * c ^ 2) / 2)) : ℝ) : ℂ) * (Q : ℂ) =
      charFun (multivariateGaussian 0 (Nh h σ T R)) x := by
    have sq : sn h σ R ^ 2 = ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2 := by rw [sn, sq_sqrt (by positivity)]
    rw [charFun_multivariateGaussian (Nh_psd _ _ _ _), inner_zero_right, hQ, ← Complex.ofReal_mul, ← exp_add, Nh_form, ← hK, ← hA, ← hB,
      ← hG, ← hF, sq_sqrt (by positivity), hc, Complex.ofReal_exp, mul_pow (sn h σ R), sq]
    congr 1
    push_cast; ring
  rw [v] at fin; exact fin

/-- **Convergence in distribution** along a sequence of chains and starts. -/
theorem sequence_limit (H : Starts h σ T R C E d κ ν s e) (f : R4 →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, f (fluct (d i) R (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) -
      WithLp.toLp 2 (Jh h σ T R *ᵥ (fluct (d i) R (e i) (s i)).ofLp)) ∂NL (E i)) atTop (𝓝 (∫ z, f z ∂multivariateGaussian 0 (Nh h σ T R))) := by
  obtain ⟨n, hn⟩ := exists_nor fun i => (H.par i).h16
  obtain ⟨Y, hY⟩ : ∃ Y : ∀ i, E i × E i → R4, Y = fun i ω => fluct (d i) R (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) -
      WithLp.toLp 2 (Jh h σ T R *ᵥ (fluct (d i) R (e i) (s i)).ofLp) := ⟨_, rfl⟩
  have mY : ∀ i, Measurable (Y i) := fun i => by
    rw [hY]; exact ((fluct_meas (d i) R (e i)).comp (measurable_step.comp measurable_prodMk_left)).sub_const _
  have mZ : ∀ i, Measurable fun ω : E i × E i => noise h σ T R (d i) (e i) ((s i).2 : E i) (n i (s i)) (n i (ks h σ (d i) (κ i) (s i) ω.1)) ω :=
    fun i => noise_meas h σ T R (d i) (e i) _ _ (n₁ := fun ζ => n i (ks h σ (d i) (κ i) (s i) ζ))
      ((hn.meas i).comp ((ks_meas h σ (d i) (κ i)).comp measurable_prodMk_left))
  have sm := step_small H hn
  have cf : ∀ x, Tendsto (fun i => ∫ ω, ch x (Y i ω) ∂NL (E i)) atTop (𝓝 (charFun (multivariateGaussian 0 (Nh h σ T R)) x)) := fun x =>
    ch_lim mY mZ (by rw [hY]; exact sm) x (noise_limit H hn x)
  let P : ℕ → ProbabilityMeasure R4 := fun i =>
    ⟨(NL (E i)).map (Y i), (Measure.isProbabilityMeasure_map_iff (mY i).aemeasurable).mpr inferInstance⟩
  let P₀ : ProbabilityMeasure R4 := ⟨multivariateGaussian 0 (Nh h σ T R), inferInstance⟩
  have t : Tendsto P atTop (𝓝 P₀) := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun x => by
    refine (cf x).congr fun i => ?_
    change _ = charFun ((NL (E i)).map (Y i)) x
    rw [charFun_apply, integral_map (mY i).aemeasurable (by fun_prop)]
    rfl
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t f).congr fun i => ?_
  change ∫ z, f z ∂(NL (E i)).map (Y i) = _
  rw [integral_map (mY i).aemeasurable f.continuous.aestronglyMeasurable, hY]

end seq

/-- **The linear recursion.** Let `(R, 0)` with `R > 0` be a fixed point of the limit map. For every `C` the distribution of
`y(s₁) - J_h y(s)` given the state `s` converges to `N(0, N_h)` as `D → ∞`, uniformly over the unit vectors `e` and the states with
`|y(s)| ≤ C`. Here `d = √D`, and the refresh has `ν² D = T` or a value close to `T`. -/
theorem one_step {h σ T R : ℝ} (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) (C : ℝ) (f : R4 →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ e : E, ‖e‖ = 1 → ∀ s : E × Dir E,
        ‖fluct d R e s‖ ≤ C → |∫ ω, f (fluct d R e (step h σ d κ ν s ω) - WithLp.toLp 2 (Jh h σ T R *ᵥ (fluct d R e s).ofLp)) ∂NL E -
          ∫ z, f z ∂multivariateGaussian 0 (Nh h σ T R)| ≤ ε := by
  by_contra hc
  push Not at hc
  choose E i1 i2 i3 i4 i5 d κ ν P hd hν e he s hs big using fun n : ℕ => hc n (1 / ((n : ℝ) + 1)) (by positivity)
  have H : Starts h σ T R C E d κ ν s e := ⟨hR, fix, P, tendsto_atTop_mono hd tendsto_natCast_atTop_atTop,
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hν tendsto_one_div_add_atTop_nhds_zero_nat), he, hs⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (sequence_limit H f)) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  exact absurd (big n) (not_lt.mpr this.le)

end RTS.JointFluctuationLimit
