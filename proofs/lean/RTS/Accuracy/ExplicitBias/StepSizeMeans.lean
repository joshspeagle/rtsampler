import RTS.Accuracy.ExplicitBias.NormalMixtureWeighted
import RTS.Accuracy.ExplicitBias.HamiltonianPreservesTarget
import RTS.Accuracy.ExplicitBias.TargetMoments
import RTS.Accuracy.Contraction.PositionDependentErrors

/-!
# Means of the size of a step under the target (paper: `thm:explicit-bias`)

`Pot` collects the hypotheses on the target `π = e^{-U}` with the mode `x₀` and `U x₀ = 0`. `mean_poly` bounds the mean of a polynomial in
`|∇U(X)|` and `|V|` with the weight `e^{ϑ U(X) + ϑ |V|²}`, and `energy` says that the motion with a refresh at its end cannot increase the
energy by more than the refresh noise.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.NearAvg

open RateTarget RateEnergy KineticRefresh NearFlow NearMix NearWgt NearMom
open RateCut (hs hs_nonneg)
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ : ℝ} {x₀ : E}

/-- **The hypotheses on the target.** The score `s = -∇U` has curvature between `m` and `M`, and its derivative `Ds` has the Lipschitz
constant `M₃`. The potential is zero at the mode `x₀`. -/
structure Pot (U : E → ℝ) (s : E → E) (Ds : E → E →L[ℝ] E) (m M M₃ : ℝ) (x₀ : E) : Prop where
  T : Tgt s m M
  zero : s x₀ = 0
  U0 : U x₀ = 0
  gr : ∀ x, HasGradientAt U (-(s x)) x
  hs : ∀ x, HasFDerivAt s (Ds x) x
  M30 : 0 ≤ M₃
  h3 : ∀ x y, ‖Ds x - Ds y‖ ≤ M₃ * ‖x - y‖

theorem Pot.hM (Q : Pot U s Ds m M M₃ x₀) (x : E) : ‖Ds x‖ ≤ M :=
  (Q.hs x).le_of_lip' Q.T.M0.le (.of_forall fun y => by have := Q.T.lip x y; rwa [norm_sub_rev x y] at this)

theorem Pot.lip (Q : Pot U s Ds m M M₃ x₀) (x y : E) : ‖s x - s y‖ ≤ M * ‖x - y‖ := by rw [norm_sub_rev]; exact Q.T.lip x y

theorem Pot.fld (Q : Pot U s Ds m M M₃ x₀) : Fld s M where
  C1 := contDiff_one_iff_fderiv.mpr ⟨fun x => (Q.hs x).differentiableAt, by
    have e : fderiv ℝ s = Ds := funext fun x => (Q.hs x).fderiv
    rw [e]
    exact (LipschitzWith.of_dist_le_mul (K := ⟨M₃, Q.M30⟩) fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact Q.h3 x y).continuous⟩
  M0 := Q.T.M0.le
  lip := Q.lip

theorem Pot.smooth (Q : Pot U s Ds m M M₃ x₀) : Smooth U s M := RateGeneral.smooth_of Q.T Q.gr

/-- **Convexity.** The potential lies above its tangents. -/
theorem Pot.tangent (Q : Pot U s Ds m M M₃ x₀) (y x : E) : U y - ⟪s y, x - y⟫ ≤ U x := by
  have T' : Tgt (fun x => s x - s y) m M := ⟨Q.T.m0, Q.T.mM, fun a b => by
    have := Q.T.two a b
    simpa only [sub_sub_sub_cancel_right] using this⟩
  have g : ∀ x, HasGradientAt (fun x => U x + ⟪s y, x⟫) (-(s x - s y)) x := fun x => by
    have h1 : HasFDerivAt (fun x => ⟪s y, x⟫) ((InnerProductSpace.toDual ℝ E) (s y)) x := ((InnerProductSpace.toDual ℝ E) (s y)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((Q.gr x).hasFDerivAt.fun_add h1).congr_fderiv ?_
    rw [← map_add]; congr 1; abel
  have := lower T' (sub_self _) g x
  rw [inner_sub_right]
  nlinarith [mul_nonneg Q.T.m0.le (sq_nonneg ‖x - y‖)]

theorem Pot.pos (Q : Pot U s Ds m M M₃ x₀) (x : E) : 0 ≤ U x := by
  have := Q.tangent x₀ x
  rwa [Q.zero, inner_zero_left, Q.U0, sub_zero] at this

/-- The gradient is bounded by the potential. -/
theorem Pot.sq_le (Q : Pot U s Ds m M M₃ x₀) (x : E) : ‖s x‖ ^ 2 ≤ 2 * M * U x := by
  have M0 := Q.T.M0
  have h := Q.smooth x ((1 / M) • s x)
  have h0 := Q.pos (x + (1 / M) • s x)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, norm_of_nonneg (by positivity)] at h
  have e : U x - 1 / M * ‖s x‖ ^ 2 + M / 2 * ((1 / M) ^ 2 * ‖s x‖ ^ 2) = U x - ‖s x‖ ^ 2 / (2 * M) := by field_simp; ring
  rw [e] at h
  have : ‖s x‖ ^ 2 / (2 * M) ≤ U x := by linarith
  rw [div_le_iff₀ (by positivity)] at this
  linarith

/-- On a segment to the mode. -/
theorem Pot.conv (Q : Pot U s Ds m M M₃ x₀) (x : E) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : U (r • x + (1 - r) • x₀) ≤ r * U x := by
  have h1 := mul_le_mul_of_nonneg_left (Q.tangent (r • x + (1 - r) • x₀) x) r0
  have h2 := mul_le_mul_of_nonneg_left (Q.tangent (r • x + (1 - r) • x₀) x₀) (sub_nonneg.mpr r1)
  have e : r * ⟪s (r • x + (1 - r) • x₀), x - (r • x + (1 - r) • x₀)⟫ + (1 - r) * ⟪s (r • x + (1 - r) • x₀), x₀ - (r • x + (1 - r) • x₀)⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have : r • (x - (r • x + (1 - r) • x₀)) + (1 - r) • (x₀ - (r • x + (1 - r) • x₀)) = 0 := by module
    rw [this, inner_zero_right]
  rw [Q.U0, mul_zero] at h2
  linarith

/-- **The energy** after the motion for the time `τ` and a refresh of the velocity. -/
theorem Pot.energy (Q : Pot U s Ds m M M₃ x₀) {h c σ k : ℝ} (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (c0 : 0 ≤ c) (hσ : σ ^ 2 = 1 - c ^ 2)
    (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8) (x u ζ : E) :
    En U k h (mv (fl s (h / 2) (x, u)) c σ ζ) ≤ 2 * U x + ‖u‖ ^ 2 + ‖ζ‖ ^ 2 := by
  have M0 := Q.T.M0
  have e := fl_energy Q.fld Q.gr (h / 2) (x, u)
  obtain ⟨z, hz⟩ : ∃ z, z = fl s (h / 2) (x, u) := ⟨_, rfl⟩
  rw [← hz] at e ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = c • z.2 + σ • ζ := ⟨_, rfl⟩
  have w1 : ‖w‖ ^ 2 ≤ ‖z.2‖ ^ 2 + ‖ζ‖ ^ 2 := by
    have a : ‖w‖ ≤ c * ‖z.2‖ + |σ| * ‖ζ‖ := by
      rw [hw]; refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, norm_of_nonneg c0, Real.norm_eq_abs]
    have b := sq_abs σ
    have a2 := pow_le_pow_left₀ (norm_nonneg w) a 2
    nlinarith [sq_nonneg (|σ| * ‖z.2‖ - c * ‖ζ‖), sq_nonneg ‖z.2‖, sq_nonneg ‖ζ‖]
  have h1 := Q.smooth z.1 ((h / 2) • w)
  have h2 := Q.sq_le z.1
  have h3 := Q.pos z.1
  rw [real_inner_smul_right, norm_smul, norm_of_nonneg (by linarith : 0 ≤ h / 2)] at h1
  have h4 : -(h / 2 * ⟪s z.1, w⟫) ≤ U z.1 / 2 + M * h ^ 2 / 4 * ‖w‖ ^ 2 := by
    have a := abs_le.mp (abs_real_inner_le_norm (s z.1) w)
    have b : h / 2 * (‖s z.1‖ * ‖w‖) ≤ U z.1 / 2 + M * h ^ 2 / 4 * ‖w‖ ^ 2 := by
      have k : 0 ≤ (‖s z.1‖ - M * h * ‖w‖) ^ 2 := sq_nonneg _
      have : M * (h / 2 * (‖s z.1‖ * ‖w‖)) ≤ M * (U z.1 / 2 + M * h ^ 2 / 4 * ‖w‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this M0
    nlinarith [mul_le_mul_of_nonneg_left a.1 (by linarith : 0 ≤ h / 2)]
  have h5 : M * h ^ 2 * ‖w‖ ^ 2 ≤ 1 / 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  have h6 : k * ‖w‖ ^ 2 ≤ 5 / 8 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
  have E1 : En U k h (mv z c σ ζ) = U (z.1 + (h / 2) • w) + k * ‖w‖ ^ 2 := by rw [hw]; rfl
  simp only at e
  rw [E1]
  nlinarith [sq_nonneg ‖w‖]

variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

theorem Pot.Uc (Q : Pot U s Ds m M M₃ x₀) : Continuous U := U_cont Q.gr

/-- **An exponential moment of the potential.** -/
theorem Pot.exp_U (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) :
    Integrable (fun x => exp (t * U x)) pr ∧ ∫ x, exp (t * U x) ∂pr ≤ exp (2 * t * Module.finrank ℝ E) := by
  have cU := Q.Uc
  have ie := int_exp Q.T Q.zero Q.gr
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - t := ⟨_, rfl⟩
  have r0 : 0 < r := by linarith
  have iF : Integrable (fun x : E => exp (-U (r • x + (1 - r) • x₀))) volume :=
    (ie.comp_add_right ((1 - r) • x₀)).comp_smul r0.ne'
  have vF : ∫ x : E, exp (-U (r • x + (1 - r) • x₀)) = (r ^ Module.finrank ℝ E)⁻¹ * ∫ x : E, exp (-U x) := by
    have := Measure.integral_comp_smul (volume : Measure E) (fun x => exp (-U (x + (1 - r) • x₀))) r
    rw [this, integral_add_right_eq_self (fun x => exp (-U x)), abs_of_nonneg (by positivity), smul_eq_mul]
  have pt : ∀ x, exp (-U x) * exp (t * U x) ≤ exp (-U (r • x + (1 - r) • x₀)) := fun x => by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have := Q.conv x r0.le (by linarith)
    rw [hr] at this ⊢
    linarith
  have iG : Integrable (fun x : E => exp (-U x) * exp (t * U x)) volume :=
    iF.mono' (by fun_prop : Continuous fun x : E => exp (-U x) * exp (t * U x)).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact pt x)
  have Z0 : 0 < ∫ x : E, exp (-U x) := integral_exp_pos ie
  refine ⟨?_, ?_⟩
  · rw [hp, integrable_tilted_iff ie]
    exact iG
  · rw [mean hp]
    calc _ ≤ (∫ x : E, exp (-U x))⁻¹ * ((r ^ Module.finrank ℝ E)⁻¹ * ∫ x : E, exp (-U x)) := by
          rw [← vF]; exact mul_le_mul_of_nonneg_left (integral_mono iG iF pt) (by positivity)
      _ = r⁻¹ ^ Module.finrank ℝ E := by rw [inv_pow]; field_simp
      _ ≤ exp (2 * t) ^ Module.finrank ℝ E := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have h1 := add_one_le_exp (2 * t)
          rw [inv_le_iff_one_le_mul₀ r0]
          nlinarith
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring

/-- The means of `1`, `|s|` and `|s|²` with the weight. -/
theorem Pot.mean_s (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) {ϑ : ℝ} (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1)
    (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) :
    (Integrable (fun x => exp (ϑ * U x)) pr ∧ ∫ x, exp (ϑ * U x) ∂pr ≤ exp (2 * ϑ * Module.finrank ℝ E)) ∧
    (Integrable (fun x => ‖s x‖ * exp (ϑ * U x)) pr ∧
      ∫ x, ‖s x‖ * exp (ϑ * U x) ∂pr ≤ √(M * Module.finrank ℝ E) * exp (2 * ϑ * Module.finrank ℝ E)) ∧
    (Integrable (fun x => ‖s x‖ ^ 2 * exp (ϑ * U x)) pr ∧
      ∫ x, ‖s x‖ ^ 2 * exp (ϑ * U x) ∂pr ≤ 21 / 5 * (M * Module.finrank ℝ E) * exp (2 * ϑ * Module.finrank ℝ E)) := by
  haveI := prob Q.T Q.zero Q.gr hp
  have cU := Q.Uc
  have cs := Q.T.cont
  have M0 := Q.T.M0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← hD] at D1 ⊢
  have D0 : 0 < D := by linarith
  have e0 := Q.exp_U hp (t := ϑ) θ0 (by linarith)
  have e2 := Q.exp_U hp (t := 2 * ϑ) (by linarith) (by linarith)
  have ed := Q.exp_U hp (t := 2 / (5 * D) + ϑ) (by positivity) (by
    have : 2 / (5 * D) ≤ 2 / 5 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith)
  obtain ⟨i2, b2⟩ := score_sq Q.T Q.zero Q.gr hp Q.hs Q.hM
  rw [← hD] at e0 e2 ed b2
  refine ⟨e0, ?_, ?_⟩
  · have m1 : MemLp (fun x => ‖s x‖) 2 pr := (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun x => ‖s x‖).aestronglyMeasurable).mpr i2
    have ee : ∀ x, exp (ϑ * U x) ^ 2 = exp (2 * ϑ * U x) := fun x => by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have m2 : MemLp (fun x => exp (ϑ * U x)) 2 pr :=
      (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun x => exp (ϑ * U x)).aestronglyMeasurable).mpr (by simp only [ee]; exact e2.1)
    refine ⟨(m2.integrable_mul m1).congr (.of_forall fun u => by simp only [Pi.mul_apply]; ring), ?_⟩
    refine abs_le_of_sq_le_sq' ((RateEss.cs2 m1 m2).trans ?_) (by positivity) |>.2
    simp only [ee]
    rw [mul_pow, sq_sqrt (by positivity), ← exp_nat_mul]
    refine mul_le_mul b2 (e2.2.trans (le_of_eq (by congr 1; push_cast; ring))) (integral_nonneg fun _ => (exp_pos _).le) (by positivity)
  · have pt : ∀ x, ‖s x‖ ^ 2 * exp (ϑ * U x) ≤ 5 * M * D * exp (-1) * exp ((2 / (5 * D) + ϑ) * U x) := fun x => by
      have h1 := add_one_le_exp (2 / (5 * D) * U x - 1)
      have h2 : U x ≤ 5 * D / 2 * exp (2 / (5 * D) * U x - 1) := by
        have : U x = 5 * D / 2 * (2 / (5 * D) * U x) := by field_simp
        nlinarith
      have e : 5 * M * D * exp (-1) * exp ((2 / (5 * D) + ϑ) * U x) = 2 * M * (5 * D / 2 * exp (2 / (5 * D) * U x - 1)) * exp (ϑ * U x) := by
        rw [add_mul, exp_add, sub_eq_add_neg, exp_add]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ((Q.sq_le x).trans ?_) (exp_pos _).le
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have iR := ed.1.const_mul (5 * M * D * exp (-1))
    have i : Integrable (fun x => ‖s x‖ ^ 2 * exp (ϑ * U x)) pr :=
      iR.mono' (by fun_prop : Continuous fun x => ‖s x‖ ^ 2 * exp (ϑ * U x)).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]; exact pt x)
    refine ⟨i, (integral_mono i iR pt).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left ed.2 (by positivity)).trans ?_
    have e : exp (2 * (2 / (5 * D) + ϑ) * D) = exp (4 / 5) * exp (2 * ϑ * D) := by rw [← exp_add]; congr 1; field_simp; ring
    have k : exp (-1) * exp (4 / 5) ≤ 21 / 25 := by
      rw [← exp_add]
      have := add_one_le_exp (1 / 5 : ℝ)
      rw [show (-1 + 4 / 5 : ℝ) = -(1 / 5) by norm_num, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith
    rw [e]
    have p : 0 ≤ 5 * M * D * exp (2 * ϑ * D) := by positivity
    calc _ = 5 * M * D * exp (2 * ϑ * D) * (exp (-1) * exp (4 / 5)) := by ring
      _ ≤ 5 * M * D * exp (2 * ϑ * D) * (21 / 25) := mul_le_mul_of_nonneg_left k p
      _ = _ := by ring

/-- The means of `1`, `|v|` and `|v|²` with the weight. -/
theorem mean_v {ϑ : ℝ} (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) :
    (Integrable (fun v : E => exp (ϑ * ‖v‖ ^ 2)) (stdGaussian E) ∧
      ∫ v : E, exp (ϑ * ‖v‖ ^ 2) ∂stdGaussian E ≤ exp (2 * ϑ * Module.finrank ℝ E)) ∧
    (Integrable (fun v : E => ‖v‖ * exp (ϑ * ‖v‖ ^ 2)) (stdGaussian E) ∧
      ∫ v : E, ‖v‖ * exp (ϑ * ‖v‖ ^ 2) ∂stdGaussian E ≤ √(Module.finrank ℝ E) * exp (2 * ϑ * Module.finrank ℝ E)) ∧
    (Integrable (fun v : E => ‖v‖ ^ 2 * exp (ϑ * ‖v‖ ^ 2)) (stdGaussian E) ∧
      ∫ v : E, ‖v‖ ^ 2 * exp (ϑ * ‖v‖ ^ 2) ∂stdGaussian E ≤ 7 / 4 * Module.finrank ℝ E * exp (2 * ϑ * Module.finrank ℝ E)) := by
  have P : Rt (0 : E →L[ℝ] E) (ContinuousLinearMap.id ℝ E) := ⟨fun _ _ => by simp, fun _ _ => rfl, fun _ => by simp⟩
  obtain ⟨⟨i1, i2, -⟩, b1, b2, -⟩ := wmom P (ϑ := ϑ / 2) (by linarith) (by linarith)
  have e : hs (ContinuousLinearMap.id ℝ E) = Module.finrank ℝ E := by simp [hs]
  have t : 2 * (ϑ / 2) = ϑ := by ring
  have t4 : 4 * (ϑ / 2) = 2 * ϑ := by ring
  rw [e] at b1 b2
  rw [sq_sqrt (Nat.cast_nonneg _)] at b2
  simp only [ContinuousLinearMap.id_apply, t, t4] at i1 i2 b1 b2
  exact ⟨gexp θ0 (by linarith), ⟨i1, b1⟩, i2, b2⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem six {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f₀ f₁ f₂ f₃ f₄ f₅ : Z → ℝ} {b₀ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (q₀ : Integrable f₀ μ ∧ ∫ z, f₀ z ∂μ ≤ b₀) (q₁ : Integrable f₁ μ ∧ ∫ z, f₁ z ∂μ ≤ b₁) (q₂ : Integrable f₂ μ ∧ ∫ z, f₂ z ∂μ ≤ b₂)
    (q₃ : Integrable f₃ μ ∧ ∫ z, f₃ z ∂μ ≤ b₃) (q₄ : Integrable f₄ μ ∧ ∫ z, f₄ z ∂μ ≤ b₄) (q₅ : Integrable f₅ μ ∧ ∫ z, f₅ z ∂μ ≤ b₅)
    {a₀ a₁ a₂ a₃ a₄ a₅ : ℝ} (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅) :
    Integrable (fun z => a₀ * f₀ z + a₁ * f₁ z + a₂ * f₂ z + a₃ * f₃ z + a₄ * f₄ z + a₅ * f₅ z) μ ∧
      ∫ z, a₀ * f₀ z + a₁ * f₁ z + a₂ * f₂ z + a₃ * f₃ z + a₄ * f₄ z + a₅ * f₅ z ∂μ ≤
        a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄ + a₅ * b₅ := by
  have J0 := q₀.1.const_mul a₀
  have J1 := q₁.1.const_mul a₁
  have J2 := q₂.1.const_mul a₂
  have J3 := q₃.1.const_mul a₃
  have J4 := q₄.1.const_mul a₄
  have J5 := q₅.1.const_mul a₅
  have I1 : Integrable (fun z => a₀ * f₀ z + a₁ * f₁ z) μ := J0.add J1
  have I2 : Integrable (fun z => a₀ * f₀ z + a₁ * f₁ z + a₂ * f₂ z) μ := I1.add J2
  have I3 : Integrable (fun z => a₀ * f₀ z + a₁ * f₁ z + a₂ * f₂ z + a₃ * f₃ z) μ := I2.add J3
  have I4 : Integrable (fun z => a₀ * f₀ z + a₁ * f₁ z + a₂ * f₂ z + a₃ * f₃ z + a₄ * f₄ z) μ := I3.add J4
  refine ⟨I4.add J5, ?_⟩
  rw [integral_add I4 J5, integral_add I3 J4, integral_add I2 J3, integral_add I1 J2, integral_add J0 J1]
  simp only [integral_const_mul]
  gcongr
  exacts [q₀.2, q₁.2, q₂.2, q₃.2, q₄.2, q₅.2]

/-- **The mean of a polynomial** of degree two in the size of the score and of the velocity. -/
theorem Pot.mean_poly (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) {ϑ : ℝ} (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1)
    (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) {a₀ a₁ a₂ a₃ a₄ a₅ : ℝ} (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅) :
    Integrable (fun w : E × E => (a₀ + a₁ * ‖s w.1‖ + a₂ * ‖w.2‖ + a₃ * (‖s w.1‖ * ‖w.2‖) + a₄ * ‖w.2‖ ^ 2 + a₅ * ‖s w.1‖ ^ 2) *
      (exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2))) (pr.prod (stdGaussian E)) ∧
    ∫ w : E × E, (a₀ + a₁ * ‖s w.1‖ + a₂ * ‖w.2‖ + a₃ * (‖s w.1‖ * ‖w.2‖) + a₄ * ‖w.2‖ ^ 2 + a₅ * ‖s w.1‖ ^ 2) *
      (exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2)) ∂pr.prod (stdGaussian E) ≤
      (a₀ + a₁ * √(M * Module.finrank ℝ E) + a₂ * √(Module.finrank ℝ E) + a₃ * (√(M * Module.finrank ℝ E) * √(Module.finrank ℝ E)) +
        a₄ * (7 / 4 * Module.finrank ℝ E) + a₅ * (21 / 5 * (M * Module.finrank ℝ E))) * exp (4 * ϑ * Module.finrank ℝ E) := by
  haveI := prob Q.T Q.zero Q.gr hp
  obtain ⟨⟨i0, b0⟩, ⟨i1, b1⟩, i2, b2⟩ := Q.mean_s hp θ0 θ1 D1
  obtain ⟨⟨j0, c0⟩, ⟨j1, c1⟩, j2, c2⟩ := mean_v (E := E) θ0 θ1
  obtain ⟨X, hX⟩ : ∃ X, X = exp (2 * ϑ * Module.finrank ℝ E) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact exp_pos _
  have eX : exp (4 * ϑ * Module.finrank ℝ E) = X * X := by rw [hX, ← exp_add]; congr 1; ring
  have M0 := Q.T.M0
  rw [← hX] at b0 b1 b2 c0 c1 c2
  rw [eX]
  have k : ∀ {f g : E → ℝ} {A B : ℝ}, Integrable f pr → Integrable g (stdGaussian E) → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → ∫ x, f x ∂pr ≤ A * X →
      ∫ v, g v ∂stdGaussian E ≤ B * X → 0 ≤ A → Integrable (fun p : E × E => f p.1 * g p.2) (pr.prod (stdGaussian E)) ∧
        ∫ p, f p.1 * g p.2 ∂pr.prod (stdGaussian E) ≤ A * B * (X * X) := fun {f g A B} hf hg f0 g0 hA hB A0 => by
    obtain ⟨i, e⟩ := prod_int hf hg
    refine ⟨i, ?_⟩
    rw [e]
    exact (mul_le_mul hA hB (integral_nonneg g0) (by positivity)).trans (le_of_eq (by ring))
  have q0 := k i0 j0 (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) (A := 1) (B := 1) (by linarith) (by linarith) zero_le_one
  have q1 := k i1 j0 (fun _ => by positivity) (fun _ => (exp_pos _).le) (B := 1) b1 (by linarith) (by positivity)
  have q2 := k i0 j1 (fun _ => (exp_pos _).le) (fun _ => by positivity) (A := 1) (by linarith) c1 zero_le_one
  have q3 := k i1 j1 (fun _ => by positivity) (fun _ => by positivity) b1 c1 (by positivity)
  have q4 := k i0 j2 (fun _ => (exp_pos _).le) (fun _ => by positivity) (A := 1) (by linarith) c2 zero_le_one
  have q5 := k i2 j0 (fun _ => by positivity) (fun _ => (exp_pos _).le) (B := 1) b2 (by linarith) (by positivity)
  have e : (fun w : E × E => (a₀ + a₁ * ‖s w.1‖ + a₂ * ‖w.2‖ + a₃ * (‖s w.1‖ * ‖w.2‖) + a₄ * ‖w.2‖ ^ 2 + a₅ * ‖s w.1‖ ^ 2) *
      (exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2))) = fun w => a₀ * (exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2)) +
      a₁ * (‖s w.1‖ * exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2)) + a₂ * (exp (ϑ * U w.1) * (‖w.2‖ * exp (ϑ * ‖w.2‖ ^ 2))) +
      a₃ * (‖s w.1‖ * exp (ϑ * U w.1) * (‖w.2‖ * exp (ϑ * ‖w.2‖ ^ 2))) + a₄ * (exp (ϑ * U w.1) * (‖w.2‖ ^ 2 * exp (ϑ * ‖w.2‖ ^ 2))) +
      a₅ * (‖s w.1‖ ^ 2 * exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2)) := funext fun w => by ring
  rw [e]
  have r := six (μ := pr.prod (stdGaussian E)) q0 q1 q2 q3 q4 q5 h0 h1 h2 h3 h4 h5
  exact ⟨r.1, r.2.trans (le_of_eq (by ring))⟩

end RTS.NearAvg
