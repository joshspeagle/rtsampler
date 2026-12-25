import RTS.Bias.AveragedStep.NoiseSourceFourthOrder
import RTS.Dynamics.Flow.StepsToFlowRate
import RTS.Dynamics.Flow.FlowInvariance
import RTS.Bias.Shadow.RayTracerFlows
import RTS.Directional.DirectionalLimit.InvarianceCriterion

/-!
# The energy along the backward flow and along the inverse step (paper: `thm:averaged`(iii), `lem:g4`, `thm:onestep`)

* `taylor_L`: `L (x + d) = L x - s(x)·d + ½ dᵀ H(x) d + O(|d|³)`.
* `energy_flow`: `L(Φ_{-h} z) - L(x) = h u·s + ½ h² (uᵀHu - c |P_u s|²) + O(h³)`, and `energy_back`: the same for the inverse
  of the clean DKD step.
* `flow_push`: the push-forward along the flow maps the density `G ρ₀` to `(G ∘ Φ_{-t}) ρ₀`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgFlow

open Sampler AvgTaylor AvgSource AvgFourth ShadowThm ShadowDensity FlowSteps FlowMap FlowRate FlowInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

theorem taylor_L (hL : ContDiff ℝ 3 L) (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x d : E, ‖x‖ ≤ R → ‖d‖ ≤ T →
    |L (x + d) - L x + ⟪scr L x, d⟫ - 1 / 2 * hu L x d| ≤ C * ‖d‖ ^ 3 := by
  obtain ⟨C, C0, hC⟩ := line (k := 3) (by exact_mod_cast hL) R T
  refine ⟨C, C0, fun x d hx hd => ?_⟩
  have k := hC x d hx 1 (by simpa using hd)
  have dL : Differentiable ℝ L := hL.differentiable (by norm_num)
  have L2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have p : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • d) d t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have ch := der_of_chain (k := 2) (F := L) (by exact_mod_cast L2) x d
    (f := fun i t => if i = 0 then L (x + t • d) else if i = 1 then -⟪scr L (x + t • d), d⟫ else hu L (x + t • d) d)
    (fun t => rfl) (fun i hi t => by
      interval_cases i
      · simpa using der_L dL (p t)
      · have h1 := ((der_scr L2 (p t)).inner ℝ (hasDerivAt_const t d)).fun_neg
        simpa [hu] using h1)
  have e1 : der L 1 x d = -⟪scr L x, d⟫ := by simpa using ch 1 (by norm_num) 0
  have e2 : der L 2 x d = hu L x d := by simpa using ch 2 le_rfl 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, der_zero, e1, e2, one_smul, abs_one, one_mul, one_pow] at k
  norm_num [Nat.factorial] at k
  refine le_trans (le_of_eq ?_) k
  congr 1; ring

/-- The change of the energy over a displacement `-h u + ½ h² c P_u s + O(h³)`. -/
theorem energy_along (hL : ContDiff ℝ 3 L) (c : ℝ) {C₀ : ℝ} (C00 : 0 ≤ C₀) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (x x' : E) (u : Dir E) (h : ℝ), ‖x‖ ≤ R → 0 ≤ h → h ≤ 1 →
      ‖x' - x + h • (u : E) - (h ^ 2 / 2) • FlowMap.tang (c • scr L x) u‖ ≤ C₀ * h ^ 3 →
      |L x' - L x - h * ⟪scr L x, (u : E)⟫ -
        h ^ 2 / 2 * (hu L x u - c * (‖scr L x‖ ^ 2 - ⟪scr L x, (u : E)⟫ ^ 2))| ≤ C * h ^ 3 := by
  have cs : Continuous (scr L) := ((cd_grad (k := 2) (by exact_mod_cast hL)).neg).continuous
  have cH : Continuous (Hess L) := (cd_Hess (k := 1) (by exact_mod_cast hL)).continuous
  obtain ⟨S₁, hS₁⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn cs.continuousOn
  set S := |S₁|
  have S0 : 0 ≤ S := abs_nonneg _
  have hS : ∀ x : E, ‖x‖ ≤ R → ‖scr L x‖ ≤ S := fun x hx => (hS₁ x (by simpa using hx)).trans (le_abs_self _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn cH.continuousOn
  set K₁ := |c| * S + C₀ with hK1
  have K10 : 0 ≤ K₁ := by positivity
  set K := 1 + K₁ with hK
  have K0 : 0 ≤ K := by positivity
  obtain ⟨C, C0, hC⟩ := taylor_L hL R K
  refine ⟨C * K ^ 3 + S * C₀ + |B| * K₁ * (K + 1), by positivity, fun x x' u h hx h0 h1 hx' => ?_⟩
  set s := scr L x with hs
  set a := FlowMap.tang (c • s) (u : E) with ha
  set d := x' - x with hd
  set r := d + h • (u : E) - (h ^ 2 / 2) • a with hr
  have sS : ‖s‖ ≤ S := hS x hx
  have HB : ‖Hess L x‖ ≤ |B| := (hB x (by simpa using hx)).trans (le_abs_self B)
  have na : ‖a‖ ≤ |c| * S := (norm_tang_le _ (norm_dir u)).trans (by
    rw [norm_smul, Real.norm_eq_abs]; gcongr)
  have h32 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h21 : h ^ 2 ≤ h := by nlinarith
  have q : ‖d + h • (u : E)‖ ≤ K₁ * h ^ 2 := by
    have e : d + h • (u : E) = r + (h ^ 2 / 2) • a := by rw [hr]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ C₀ * h ^ 3 + h ^ 2 / 2 * (|c| * S) := by gcongr
      _ ≤ C₀ * h ^ 2 + h ^ 2 * (|c| * S) := by
          gcongr; linarith [sq_nonneg h]
      _ = _ := by rw [hK1]; ring
  have nu : ‖h • (u : E)‖ = h := by rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg h0]
  have nd : ‖d‖ ≤ K * h := by
    have e : d = d + h • (u : E) - h • (u : E) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [nu]
    calc _ ≤ K₁ * h + h := by gcongr; exact q.trans (by gcongr)
      _ = _ := by rw [hK]; ring
  have t := hC x d hx (nd.trans (mul_le_of_le_one_right K0 h1))
  rw [show x + d = x' by rw [hd]; abel] at t
  have i1 : ⟪s, d⟫ = -(h * ⟪s, (u : E)⟫) + h ^ 2 / 2 * (c * (‖s‖ ^ 2 - ⟪s, (u : E)⟫ ^ 2)) + ⟪s, r⟫ := by
    have e : d = -(h • (u : E)) + (h ^ 2 / 2) • a + r := by rw [hr]; abel
    conv_lhs => rw [e]
    rw [inner_add_right, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right, ha, FlowMap.tang,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (u : E) s]
    ring
  have i2 : |⟪s, r⟫| ≤ S * C₀ * h ^ 3 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ S * (C₀ * h ^ 3) := by gcongr
      _ = _ := by ring
  have i3 : |hu L x d - h ^ 2 * hu L x u| ≤ |B| * K₁ * (K + 1) * h ^ 3 := by
    have e : hu L x d - h ^ 2 * hu L x u =
        ⟪Hess L x (d + h • (u : E)), d⟫ - ⟪Hess L x (h • (u : E)), d + h • (u : E)⟫ := by
      simp only [hu, _root_.map_add, _root_.map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have j1 : |⟪Hess L x (d + h • (u : E)), d⟫| ≤ |B| * (K₁ * h ^ 2) * (K * h) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      exact ((Hess L x).le_opNorm _).trans (by gcongr)
    have j2 : |⟪Hess L x (h • (u : E)), d + h • (u : E)⟫| ≤ |B| * h * (K₁ * h ^ 2) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      exact ((Hess L x).le_opNorm _).trans (by rw [nu]; gcongr)
    calc _ ≤ |B| * (K₁ * h ^ 2) * (K * h) + |B| * h * (K₁ * h ^ 2) := add_le_add j1 j2
      _ = _ := by ring
  have t' : C * ‖d‖ ^ 3 ≤ C * K ^ 3 * h ^ 3 := by
    calc _ ≤ C * (K * h) ^ 3 := by gcongr
      _ = _ := by ring
  have e : L x' - L x - h * ⟪s, (u : E)⟫ - h ^ 2 / 2 * (hu L x u - c * (‖s‖ ^ 2 - ⟪s, (u : E)⟫ ^ 2)) =
      (L x' - L x + ⟪s, d⟫ - 1 / 2 * hu L x d) + (-⟪s, r⟫) + 1 / 2 * (hu L x d - h ^ 2 * hu L x u) := by
    rw [i1]; ring
  rw [e]
  have i4 : |1 / 2 * (hu L x d - h ^ 2 * hu L x u)| ≤ |B| * K₁ * (K + 1) * h ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans i3
  have i5 : |-⟪s, r⟫| ≤ S * C₀ * h ^ 3 := by rw [abs_neg]; exact i2
  calc _ ≤ C * K ^ 3 * h ^ 3 + S * C₀ * h ^ 3 + |B| * K₁ * (K + 1) * h ^ 3 :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (t.trans t') i5)) i4)
    _ = _ := by ring

/-- The start point of the clean DKD step with end point `z`: the flip of the step from the flipped point. -/
noncomputable def back (c : ℝ) (s : E → E) (h : ℝ) (z : Phase E) : Phase E :=
  (z.1 - (h / 2) • (z.2 : E) - (h / 2) • (KK (-(h * c) • s (z.1 - (h / 2) • (z.2 : E))) z.2 : E),
    KK (-(h * c) • s (z.1 - (h / 2) • (z.2 : E))) z.2)

theorem back_eq (c : ℝ) (s : E → E) (h : ℝ) (z : Phase E) :
    back c s h z = Sampler.flip (st (fun x => c • s x) ((DKD 1).map (scale h)) (Sampler.flip z)) := by
  obtain ⟨x, u⟩ := z
  have e : -(h * c) • s (x - (h / 2) • (u : E)) = -(h • c • s (x + (h / 2) • ((-u : Dir E) : E))) := by
    rw [show x + (h / 2) • ((-u : Dir E) : E) = x - (h / 2) • (u : E) by simp [sub_eq_add_neg]]; module
  simp only [back, Sampler.flip, st_dkd]
  rw [e, KK_neg_left]
  ext
  · simp [sub_eq_add_neg]
  · simp

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem cd_field (hL : ContDiff ℝ 3 L) (c : ℝ) : ContDiff ℝ 2 fun x => c • scr L x :=
  contDiff_const.smul (cd_grad (k := 2) (by exact_mod_cast hL)).neg

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The energy along the backward flow** through the second order. -/
theorem energy_flow (hL : ContDiff ℝ 3 L) (c R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
    |L (flow (fun x => c • scr L x) (-h) z).1 - L z.1 - h * ⟪scr L z.1, (z.2 : E)⟫ -
      h ^ 2 / 2 * (hu L z.1 z.2 - c * (‖scr L z.1‖ ^ 2 - ⟪scr L z.1, (z.2 : E)⟫ ^ 2))| ≤ C * h ^ 3 := by
  obtain ⟨C₀, C00, h₀⟩ := flow_local2 (cd_field hL c) R
  obtain ⟨C, C0, hC⟩ := energy_along hL c C00 R
  refine ⟨C, C0, fun z h hz h0 h1 => hC _ _ _ h hz h0 h1 ?_⟩
  have k := (h₀ h h0 h1 (Sampler.flip z) hz).1
  rw [flow_neg ((cd_field hL c).of_le (by norm_num)).locallyLipschitz]
  refine le_trans (le_of_eq ?_) k
  congr 1
  simp only [Sampler.flip, coe_neg_sphere, tang_neg, smul_neg]
  abel

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The energy along the inverse clean step** through the second order. -/
theorem energy_back (hL : ContDiff ℝ 3 L) (c R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
    |L (back c (scr L) h z).1 - L z.1 - h * ⟪scr L z.1, (z.2 : E)⟫ -
      h ^ 2 / 2 * (hu L z.1 z.2 - c * (‖scr L z.1‖ ^ 2 - ⟪scr L z.1, (z.2 : E)⟫ ^ 2))| ≤ C * h ^ 3 := by
  obtain ⟨C₀, C00, h₀⟩ := dkd_local2 (cd_field hL c) R
  obtain ⟨C, C0, hC⟩ := energy_along hL c C00 R
  refine ⟨C, C0, fun z h hz h0 h1 => hC _ _ _ h hz h0 h1 ?_⟩
  have k := (h₀ h h0 h1 (Sampler.flip z) hz).1
  rw [back_eq]
  refine le_trans (le_of_eq ?_) k
  congr 1
  simp only [Sampler.flip, coe_neg_sphere, tang_neg, smul_neg]
  abel

/-- **Push-forward along the flow.** For every `G` and every `f`, `∫ f(Φ_t z) G(z) ρ₀ = ∫ f(z) G(Φ_{-t} z) ρ₀`, so the
adjoint `e^{t(𝒜+ℬ)*}` maps the density `G ρ₀` to `(G ∘ Φ_{-t}) ρ₀`. -/
theorem flow_push (hL : ContDiff ℝ 2 L) (hD : 2 ≤ Module.finrank ℝ E) (t : ℝ) (G f : Phase E → ℝ) :
    ∫ z : Phase E, G z * rho0 L z * f (flow (fun x => nn⁻¹ • scr L x) t z) ∂((volume : Measure E).prod (unif E)) =
      ∫ z : Phase E, G (flow (fun x => nn⁻¹ • scr L x) (-t) z) * rho0 L z * f z ∂((volume : Measure E).prod (unif E)) := by
  have hF : LocallyLipschitz fun x => nn⁻¹ • scr L x :=
    (contDiff_const.smul (cd_grad (k := 1) (by exact_mod_cast hL)).neg : ContDiff ℝ 1 _).locallyLipschitz
  have sc : Score L (scr L) := Score.of_contDiff hL
  have mp := flow_target sc hD t
  have e : ∀ g : Phase E → ℝ, ∫ z, g z ∂rho L = ∫ z : Phase E, rho0 L z * g z ∂((volume : Measure E).prod (unif E)) :=
    fun g => AnisoInvariance.integral_rho hL.continuous.measurable g
  have k := mp.integral_comp (flowHomeo hF t).measurableEmbedding
    fun z => G (flow (fun x => nn⁻¹ • scr L x) (-t) z) * f z
  simp only [flow_neg_flow hF] at k
  rw [e, e] at k
  refine (Eq.trans ?_ k).trans ?_ <;> refine integral_congr_ae (.of_forall fun z => ?_) <;> simp only <;> ring

end RTS.AvgFlow
