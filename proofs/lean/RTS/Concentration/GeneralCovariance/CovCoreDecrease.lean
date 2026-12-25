import RTS.Concentration.GeneralCovariance.CovObservables
import RTS.Concentration.UniformStep.UniformCoreDecrease
import RTS.Concentration.UniformStep.UniformLyapunovGlue

/-!
# Decrease of the bounded Lyapunov function over one noisy step, with a weight that grows along a trajectory
(`ass:C`, constants that do not depend on the step)

`Vt e M₂ τ = Vc e M₂ + τ e²/4 (R - 1)² e^{-2R}` (cut off at large `R`). It decreases along the limit flow while `τ` grows at a
bounded rate, and `Vt e M₂ 0 (R, 0) ≤ Vt e M₂ 1 (R, Q)`, so that a full refresh at `τ = 1` does not raise it.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.StepUCore

open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarFlow DstarCore
open StepUNoise StepUObs CoordDrift

/-- The refresh rate of a member of the family: the refresh factor is `1 - gr h`. -/
noncomputable def gr (h d ν : ℝ) : ℝ := (1 - 1 / √(1 + ν ^ 2 * d ^ 2)) / h

theorem gr_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γn Γ h σ d κ ν : ℝ}
    (P : Reg E γn Γ h σ d κ ν) : 0 ≤ gr h d ν ∧ gr h d ν ≤ Γ ∧ 1 / √(1 + ν ^ 2 * d ^ 2) = 1 - gr h d ν * h := by
  have h0 := P.par.h0
  have r := P.rho.2
  have H := P.href
  refine ⟨div_nonneg (by linarith) h0.le, ?_, by unfold gr; field_simp; ring⟩
  rw [gr, div_le_iff₀ h0]; linarith

/-- The direction of the limit flow. -/
noncomputable def wf (γ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (2 * z.2, 1 - (z.1 - z.2 ^ 2) - γ * z.2)

set_option maxHeartbeats 1000000 in
/-- A `C²` function of `(R, Q)` that vanishes for large `R`, over one noisy step. The term of order `h²` and the largest step do
not depend on the noise. -/
theorem core_gen {γn Γ M₂ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hM₂ : 0 ≤ M₂) {V : ℝ × ℝ → ℝ} (cV : ContDiff ℝ 2 V)
    (V0 : ∀ z : ℝ × ℝ, M₂ ≤ z.1 → V z = 0) : ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ → ∀ s : E × Dir E,
      ∫ ω, V (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        V (obs s) + h * fderiv ℝ V (obs s) (wf (γn + gr h d ν) (obs s)) + C * h ^ 2 + C' * (h / d ^ 2) ∧
      |fderiv ℝ V (obs s) (wf (γn + gr h d ν) (obs s))| ≤ C := by
  obtain ⟨m, hm⟩ : ∃ m, m = √M₂ + 1 := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by rw [hm]; linarith [sqrt_nonneg M₂]
  obtain ⟨h₂, h20, h21, N'⟩ := near_obsK hγ hΓ (by linarith : (1 : ℝ) ≤ m + 1)
  obtain ⟨C₁, h₃, C10, h30, h31, HF⟩ := F_flow hγ hΓ (by linarith : (0 : ℝ) ≤ m)
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * m + (1 + m ^ 2 + (γn + Γ) * m) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (m + 2) ^ 2 + W + C₁ := ⟨_, rfl⟩
  obtain ⟨C₂, C20, HV⟩ := expand_fderiv cV A
  refine ⟨C₂ * W + C₂ * C₁ + C₂ * (W + C₁) ^ 2, min h₂ h₃, by positivity, by positivity,
    (min_le_left _ _).trans h21, fun c' => ?_⟩
  obtain ⟨B, B', N⟩ := N' c'
  obtain ⟨S, hS⟩ : ∃ S, S = |B 0| + |B' 0| + |B 1| + |B' 1| := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  refine ⟨C₂ * S, by positivity, fun E _ _ _ _ _ K h σ d κ ν P NK hh s => ?_⟩
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans (min_le_left _ _)).trans h21
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have ε2 : h / d ^ 2 ≤ h := div_le_self h0.le (by linarith [P.d16])
  have hR0 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
  rcases le_or_gt m ‖s.1‖ with hX | hX
  · -- the cut-off region
    have z1 : ∀ x : E, ‖x - s.1‖ ≤ h → M₂ ≤ ‖x‖ ^ 2 := fun x hx => by
      have := norm_sub_norm_le s.1 x
      rw [norm_sub_rev] at this
      have h3 : √M₂ ≤ ‖x‖ := by linarith
      calc M₂ = √M₂ ^ 2 := (sq_sqrt hM₂).symm
        _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) h3 2
    have z0 : M₂ ≤ (obs s).1 := z1 s.1 (by simpa using h0.le)
    have zz : ∀ ω, V (obs (stepK h σ d κ ν K (s, ω))) = 0 := fun ω => V0 _ (z1 _ (step_norm h0.le s _))
    have z2 : M₂ < (obs s).1 := by
      have : √M₂ < ‖s.1‖ := by linarith
      calc M₂ = √M₂ ^ 2 := (sq_sqrt hM₂).symm
        _ < _ := pow_lt_pow_left₀ this (sqrt_nonneg _) (by norm_num)
    have ev : V =ᶠ[𝓝 (obs s)] fun _ => 0 := by
      have : ∀ᶠ y : ℝ × ℝ in 𝓝 (obs s), M₂ < y.1 := (continuous_fst.tendsto _).eventually (lt_mem_nhds z2)
      filter_upwards [this] with y hy using V0 y hy.le
    have fd : fderiv ℝ V (obs s) = 0 := by rw [ev.fderiv_eq]; simp
    have fw : ∀ x, fderiv ℝ V (obs s) x = 0 := fun x => by rw [fd]; rfl
    simp only [zz, integral_zero, V0 _ z0, fw, mul_zero, add_zero, zero_add, abs_zero]
    have : 0 ≤ C₂ * S * (h / d ^ 2) := by positivity
    constructor <;> positivity
  -- the bounded region
  have hQ2 := obs_le s
  have hR : (obs s).1 ≤ m ^ 2 := by rw [hR0]; exact pow_le_pow_left₀ (norm_nonneg _) hX.le 2
  have R0 : 0 ≤ (obs s).1 := by rw [hR0]; positivity
  have hQ : |(obs s).2| ≤ m := abs_le_of_sq_le_sq (hQ2.trans hR) (by linarith)
  have hmid : ‖mid h s.1 s.2‖ ≤ m + 1 := by
    refine (norm_add_le _ _).trans (add_le_add hX.le ?_)
    rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
  obtain ⟨N1, N2⟩ := N E K h σ d κ ν P NK (hh.trans (min_le_left _ _)) s hmid
  obtain ⟨g0, g1, hg⟩ := gr_spec P
  generalize gr h d ν = g at *
  obtain ⟨b1, b2⟩ := HF h g _ _ h0 (hh.trans (min_le_right _ _)) g0 g1 hQ2 hR
  obtain ⟨F, hF⟩ : ∃ F, F = Fl h σ (ν ^ 2 * d ^ 2) (obs s) := ⟨_, rfl⟩
  have e1 : F1 h (2 * γn * h) (obs s).1 (obs s).2 = F.1 := by rw [hF]; simp only [Fl, P.s_eq]
  have e2 : F2 h (2 * γn * h) (1 - g * h) (obs s).1 (obs s).2 = F.2 := by rw [hF]; simp only [Fl, P.s_eq, hg]
  rw [e1] at b1
  rw [e2] at b2
  rw [← hF] at N1 N2
  obtain ⟨z, hz⟩ : ∃ z, z = obs s := ⟨_, rfl⟩
  rw [← hz] at b1 b2 hR R0 hQ hQ2 ⊢
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, w = (2 * z.2, 1 - (z.1 - z.2 ^ 2) - (γn + g) * z.2) := ⟨_, rfl⟩
  have qb := abs_le.mp hQ
  have m0 : 0 ≤ z.1 - z.2 ^ 2 := by linarith
  have w1 : |w.1| ≤ W := by
    rw [hw, hW]; simp only [abs_mul, abs_two]; nlinarith [mul_nonneg (add_pos_of_pos_of_nonneg hγ hΓ).le (by linarith : 0 ≤ m)]
  have w2 : |w.2| ≤ W := by
    have t1 : |(γn + g) * z.2| ≤ (γn + Γ) * m := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul (by linarith) hQ (abs_nonneg _) (by linarith)
    have t2 := abs_le.mp t1
    rw [hw, hW]; simp only; rw [abs_le]
    constructor <;> nlinarith [sq_nonneg z.2]
  have nw : ‖w‖ ≤ W := by rw [Prod.norm_def]; exact max_le w1 w2
  have nr : ‖F - z - h • w‖ ≤ C₁ * h ^ 2 := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; refine le_trans (le_of_eq ?_) b1; congr 1; rw [hw]; simp
    · rw [Real.norm_eq_abs]; refine le_trans (le_of_eq ?_) b2; congr 1; rw [hw]; simp
  have nd : ‖F - z‖ ≤ (W + C₁) * h := by
    have h2 : ‖F - z‖ ≤ ‖F - z - h • w‖ + ‖h • w‖ := by
      have := norm_add_le (F - z - h • w) (h • w); rwa [sub_add_cancel] at this
    rw [norm_smul, Real.norm_of_nonneg h0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left nw h0.le
    have h4 : C₁ * h ^ 2 ≤ C₁ * h := by gcongr; nlinarith
    linarith
  have m2 : m ^ 2 ≤ (m + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have m3 : m + 2 ≤ (m + 2) ^ 2 := by nlinarith
  have box : ∀ x : ℝ × ℝ, |x.1| ≤ (m + 2) ^ 2 + W + C₁ → |x.2| ≤ (m + 2) ^ 2 + W + C₁ → x ∈ Icc (-A) A ×ˢ Icc (-A) A :=
    fun x h1 h2 => by rw [hA]; exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have zB : z ∈ Icc (-A) A ×ˢ Icc (-A) A := box z (by rw [abs_of_nonneg R0]; linarith) (by linarith)
  have dF : ‖F - z‖ ≤ W + C₁ := nd.trans (mul_le_of_le_one_right (by positivity) h1)
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at dF
  have FB : F ∈ Icc (-A) A ×ˢ Icc (-A) A := by
    refine box F ?_ ?_
    · have := abs_add_le (F.1 - z.1) z.1
      rw [sub_add_cancel, abs_of_nonneg R0] at this
      have h5 : |F.1 - z.1| ≤ W + C₁ := dF.1
      linarith
    · have := abs_add_le (F.2 - z.2) z.2
      rw [sub_add_cancel] at this
      have h5 : |F.2 - z.2| ≤ W + C₁ := dF.2
      linarith
  have B1 : ∀ ω, obs (stepK h σ d κ ν K (s, ω)) ∈ Icc (-A) A ×ˢ Icc (-A) A := fun ω => by
    have h2 : ‖(stepK h σ d κ ν K (s, ω)).1‖ ≤ m + 2 := by
      have := norm_sub_norm_le (stepK h σ d κ ν K (s, ω)).1 s.1
      have : ‖(stepK h σ d κ ν K (s, ω)).1 - s.1‖ ≤ h := step_norm h0.le s _
      linarith
    have h3 : (obs (stepK h σ d κ ν K (s, ω))).1 ≤ (m + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : 0 ≤ (obs (stepK h σ d κ ν K (s, ω))).1 := sq_nonneg _
    have h5 := abs_le_of_sq_le_sq ((obs_le _).trans h3) (by linarith)
    exact box _ (by rw [abs_of_nonneg h4]; linarith) (by linarith)
  -- the mean of `V` after the step
  obtain ⟨L1, L2⟩ := HV F FB
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have E1 : ∫ ω, V (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤ V F + C₂ * S * (h / d ^ 2) := by
    rw [hS]
    refine near_two (V := V) (l := fderiv ℝ V F (1, 0)) (m := fderiv ℝ V F (0, 1)) N1 N2 cV.continuous.measurable ε0 ?_ ?_
      fun ω => ?_
    · have := (fderiv ℝ V F).le_opNorm (1, 0); rw [n1, mul_one] at this; exact this.trans L1
    · have := (fderiv ℝ V F).le_opNorm (0, 1); rw [n2, mul_one] at this; exact this.trans L1
    · have := L2 _ (B1 ω)
      change |V (obs (stepK h σ d κ ν K (s, ω))) - V F - (fderiv ℝ V F (1, 0) * ((obs (stepK h σ d κ ν K (s, ω))).1 - F.1) +
        fderiv ℝ V F (0, 1) * ((obs (stepK h σ d κ ν K (s, ω))).2 - F.2))| ≤
          C₂ * (((obs (stepK h σ d κ ν K (s, ω))).1 - F.1) ^ 2 + ((obs (stepK h σ d κ ν K (s, ω))).2 - F.2) ^ 2)
      obtain ⟨y, hy⟩ : ∃ y, y = obs (stepK h σ d κ ν K (s, ω)) := ⟨_, rfl⟩
      rw [← hy] at this ⊢
      have e : fderiv ℝ V F (y - F) = fderiv ℝ V F (1, 0) * (y.1 - F.1) + fderiv ℝ V F (0, 1) * (y.2 - F.2) := by
        have : y - F = (y.1 - F.1) • ((1 : ℝ), (0 : ℝ)) + (y.2 - F.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [← e]
      refine this.trans (mul_le_mul_of_nonneg_left ?_ C20)
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_cases |y.1 - F.1| |y.2 - F.2| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, sq_abs]
      · linarith [sq_nonneg (y.2 - F.2)]
      · linarith [sq_nonneg (y.1 - F.1)]
  -- `V` at the image of the limit map
  obtain ⟨G1, G2⟩ := HV z zB
  have E2 : V F ≤ V z + h * fderiv ℝ V z w + C₂ * C₁ * h ^ 2 + C₂ * (W + C₁) ^ 2 * h ^ 2 := by
    have t1 := (abs_le.mp (G2 F FB)).2
    have t2 : fderiv ℝ V z (F - z) = h * fderiv ℝ V z w + fderiv ℝ V z (F - z - h • w) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]; congr 1; abel
    have t3 : fderiv ℝ V z (F - z - h • w) ≤ C₂ * (C₁ * h ^ 2) :=
      (le_abs_self _).trans (((fderiv ℝ V z).le_opNorm _).trans (mul_le_mul G1 nr (norm_nonneg _) C20))
    have t4 : ‖F - z‖ ^ 2 ≤ ((W + C₁) * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nd 2
    have t5 := mul_le_mul_of_nonneg_left t4 C20
    rw [t2] at t1; linarith
  have t1 : |fderiv ℝ V z w| ≤ C₂ * W := ((fderiv ℝ V z).le_opNorm _).trans (mul_le_mul G1 nw (norm_nonneg _) C20)
  have ew : wf (γn + g) z = w := by rw [hw]; rfl
  rw [ew]
  refine ⟨?_, t1.trans ?_⟩
  · have : 0 ≤ C₂ * W * h ^ 2 := by positivity
    linarith
  · linarith [(by positivity : 0 ≤ C₂ * C₁ + C₂ * (W + C₁) ^ 2)]

/-! ### The second function -/

noncomputable def Sb (z : ℝ × ℝ) : ℝ := (z.1 - 1) ^ 2 * exp (-(2 * z.1))
noncomputable def Sc (M₂ : ℝ) (z : ℝ × ℝ) : ℝ := smoothTransition (M₂ - z.1) * Sb z
/-- The bounded Lyapunov function with weight `τ`. -/
noncomputable def Vt (e M₂ τ : ℝ) (z : ℝ × ℝ) : ℝ := Vc e M₂ z + τ * (e ^ 2 / 4) * Sc M₂ z

theorem contDiff_Sb {n : WithTop ℕ∞} : ContDiff ℝ n Sb := by unfold Sb; fun_prop

theorem contDiff_Sc (M₂ : ℝ) : ContDiff ℝ 2 (Sc M₂) := by
  have h1 : ContDiff ℝ 2 fun z : ℝ × ℝ => smoothTransition (M₂ - z.1) :=
    smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ => M₂ - z.1)
  exact h1.mul contDiff_Sb

theorem Sc_eq {M₂ : ℝ} {z : ℝ × ℝ} (h : z.1 ≤ M₂ - 1) : Sc M₂ z = Sb z := by
  rw [Sc, smoothTransition.one_of_one_le (by linarith), one_mul]

theorem Sc_zero {M₂ : ℝ} {z : ℝ × ℝ} (h : M₂ ≤ z.1) : Sc M₂ z = 0 := by
  rw [Sc, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem Sb_bdd {z : ℝ × ℝ} (hz : 0 ≤ z.1) : 0 ≤ Sb z ∧ Sb z ≤ 1 := by
  refine ⟨by unfold Sb; positivity, ?_⟩
  have x1 : (z.1 - 1) ^ 2 ≤ exp z.1 ^ 2 := by
    have := add_one_le_exp z.1
    refine sq_le_sq' ?_ ?_ <;> linarith
  have e2 : exp (-(2 * z.1)) = (exp z.1 ^ 2)⁻¹ := by rw [← exp_nat_mul, exp_neg]; push_cast; ring_nf
  have p : 0 < exp z.1 ^ 2 := by positivity
  rw [Sb, e2, ← div_eq_mul_inv]; exact (div_le_one p).mpr x1

theorem Sc_bdd {M₂ : ℝ} {z : ℝ × ℝ} (hz : 0 ≤ z.1) : 0 ≤ Sc M₂ z ∧ Sc M₂ z ≤ 1 := by
  obtain ⟨h0, h1⟩ := Sb_bdd hz
  have s0 := smoothTransition.nonneg (M₂ - z.1)
  exact ⟨mul_nonneg s0 h0, mul_le_one₀ (smoothTransition.le_one _) h0 h1⟩

theorem fderiv_Sb (R Q x y : ℝ) : fderiv ℝ Sb (R, Q) (x, y) = (2 * (R - 1) - 2 * (R - 1) ^ 2) * x * exp (-(2 * R)) := by
  have c1 : HasDerivAt (fun t : ℝ => R + t * x) x 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add R
  have h1 := deriv_line ((contDiff_Sb.differentiable (n := 1) (by norm_num)) (R, Q)) x y
  have h2 : HasDerivAt (fun t : ℝ => Sb (R + t * x, Q + t * y)) ((2 * (R - 1) - 2 * (R - 1) ^ 2) * x * exp (-(2 * R))) 0 := by
    have e2 : HasDerivAt (fun t : ℝ => exp (-(2 * (R + t * x)))) (exp (-(2 * (R + 0 * x))) * -(2 * x)) 0 :=
      (c1.const_mul 2).fun_neg.exp
    have h3 := ((c1.sub_const 1).fun_pow 2).fun_mul e2
    refine HasDerivAt.congr_deriv (f := fun t : ℝ => Sb (R + t * x, Q + t * y)) h3 ?_
    simp only [zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  exact h1.unique h2

/-- The flow decreases `Vb` for every small weight `e` of the cross term. -/
theorem flow_decr {γn Γ e g R Q : ℝ} (hγ : 0 < γn) (e0 : 0 < e) (he : e * (5 + (γn + Γ) ^ 2 / 2) ≤ γn) (g0 : 0 ≤ g) (g1 : g ≤ Γ)
    (hR : 0 ≤ R) : fderiv ℝ (Vb e) (R, Q) (wf (γn + g) (R, Q)) ≤ -Db γn e (R, Q) := by
  rw [wf, fderiv_Vb, Db]
  obtain ⟨γ, hg⟩ : ∃ γ, γ = γn + g := ⟨_, rfl⟩
  rw [← hg]
  have hγ1 : γn ≤ γ := by linarith
  have he' : e * (5 + γ ^ 2 / 2) ≤ γn := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ e0.le) he
    have : γ ^ 2 ≤ (γn + Γ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have x0 := exp_pos (-(2 * R))
  have x1 : exp (-(2 * R)) ≤ exp (-R) := exp_le_exp.mpr (by linarith)
  simp only
  generalize exp (-(2 * R)) = E₂ at *
  generalize exp (-R) = E₁ at *
  have k1 : 0 ≤ e * E₂ * ((R - 1 + γ * Q) ^ 2 / 2 + 3 * R * Q ^ 2) := by positivity
  have k2 : 0 ≤ (2 * γ - γn) * Q ^ 2 * (E₁ - E₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have k3 : 0 ≤ (2 * γ - γn - e * (5 + γ ^ 2 / 2)) * Q ^ 2 * E₂ :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) x0.le
  nlinarith

/-- Along the flow the second function grows at most at the rate at which `Vb` decreases. -/
theorem flow_Sb {γ R Q : ℝ} (hR : 0 ≤ R) :
    fderiv ℝ Sb (R, Q) (wf γ (R, Q)) ≤ 4 * (exp (-R) * Q ^ 2 + exp (-(2 * R)) * (R - 1) ^ 2) := by
  rw [wf, fderiv_Sb]
  have x0 := exp_pos (-R)
  have e2 : exp (-(2 * R)) = exp (-R) ^ 2 := by rw [← exp_nat_mul]; push_cast; ring_nf
  have k : (2 - R) ^ 2 * exp (-R) ≤ 4 := by
    have h1 := quadratic_le_exp_of_nonneg hR
    have h2 : exp R * exp (-R) = 1 := by rw [← exp_add]; simp
    calc (2 - R) ^ 2 * exp (-R) ≤ 4 * exp R * exp (-R) := by gcongr; nlinarith
      _ = 4 := by rw [mul_assoc, h2, mul_one]
  rw [e2]
  simp only
  generalize exp (-R) = x at *
  have k1 := mul_nonneg x0.le (sq_nonneg (Q - (R - 1) * (2 - R) * x / 2))
  have k2 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (R - 1) ^ 2 * x ^ 2 / 4)
  nlinarith

/-- A full refresh at the end of a trajectory: `Q` becomes `0` and the weight falls from `1` to `0`. -/
theorem Vt_refresh {e M₂ R : ℝ} (Q : ℝ) (hR : 0 ≤ R) : Vt e M₂ 0 (R, 0) ≤ Vt e M₂ 1 (R, Q) := by
  have s0 := smoothTransition.nonneg (M₂ - R)
  have key : Vb e (R, 0) ≤ Vb e (R, Q) + e ^ 2 / 4 * Sb (R, Q) := by
    have x0 := exp_pos (-R)
    have x1 : exp (-R) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have e2 : exp (-(2 * R)) = exp (-R) ^ 2 := by rw [← exp_nat_mul]; push_cast; ring_nf
    simp only [Vb, Sb, e2]
    generalize exp (-R) = x at *
    have k1 := mul_nonneg x0.le (sq_nonneg (Q + e * (R - 1) * x / 2))
    have k2 : 0 ≤ e ^ 2 / 4 * (R - 1) ^ 2 * x ^ 2 * (1 - x) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have := mul_le_mul_of_nonneg_left key s0
  simp only [Vt, Vc, Sc] at *
  linarith

theorem Vt_bdd {e M₂ τ : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1 / 4) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    |Vt e M₂ τ z| ≤ 2 := by
  have h1 := DstarGlue.Vc_bdd (M₂ := M₂) e0 hz
  obtain ⟨s0, s1⟩ := Sc_bdd (M₂ := M₂) ((sq_nonneg z.2).trans hz)
  have h2 : |τ * (e ^ 2 / 4) * Sc M₂ z| ≤ 1 * (1 / 4) * 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : e ^ 2 / 4 ≤ 1 / 4 := by nlinarith
    gcongr
  refine (abs_add_le _ _).trans ?_
  linarith

theorem measurable_Vt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (e M₂ τ : ℝ) : Measurable fun s : E × Dir E => Vt e M₂ τ (obs s) := by
  have c : Continuous (Vt e M₂ τ) :=
    (contDiff_Vc e M₂).continuous.add (continuous_const.mul (contDiff_Sc M₂).continuous)
  exact c.measurable.comp measurable_obs

/-- `Vt` over one step in which the weight grows from `τ` to `τ' ≤ τ + h/a₀`. -/
theorem core_drift {γn Γ e M₂ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) (hM₂ : 0 ≤ M₂) (e0 : 0 < e)
    (e1 : e * (5 + (γn + Γ) ^ 2 / 2) ≤ γn) (e2 : e ^ 2 ≤ γn / 2) (e3 : e * (1 + 1 / (4 * a₀)) ≤ 1 / 4) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      ∫ ω, Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤ Vt e M₂ τ (obs s) + C * h + C' * (h / d ^ 2) ∧
      ((obs s).1 < M₂ - 1 → ∫ ω, Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        Vt e M₂ τ (obs s) - h / 2 * Db γn e (obs s) + C * h ^ 2 + C' * (h / d ^ 2)) := by
  obtain ⟨C₁, h₁, C10, h10, h11, H1⟩ := core_gen hγ hΓ hM₂ (contDiff_Vc e M₂) fun z hz => Vc_zero hz
  obtain ⟨C₂, h₂, C20, h20, h21, H2⟩ := core_gen hγ hΓ hM₂ (contDiff_Sc M₂) fun z hz => Sc_zero hz
  have e4 : e ≤ 1 / 4 := by
    have : 0 ≤ e * (1 / (4 * a₀)) := by positivity
    linarith
  have q1 : e ^ 2 / 4 ≤ 1 := by nlinarith
  refine ⟨2 * C₁ + 2 * C₂ + 1 / a₀, min h₁ h₂, by positivity, by positivity, (min_le_left _ _).trans h11, fun c' => ?_⟩
  obtain ⟨D₁, D10, H1⟩ := H1 c'
  obtain ⟨D₂, D20, H2⟩ := H2 c'
  refine ⟨D₁ + D₂, by positivity, fun E _ _ _ _ _ K h σ d κ ν P NK hh τ τ' t0 tt t1 t3 s => ?_⟩
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans (min_le_left _ _)).trans h11
  have ε0 := (P.eps_le h1).1
  obtain ⟨F1, G1⟩ := H1 E K h σ d κ ν P NK (hh.trans (min_le_left _ _)) s
  obtain ⟨F2, G2⟩ := H2 E K h σ d κ ν P NK (hh.trans (min_le_right _ _)) s
  obtain ⟨g0, g1, -⟩ := gr_spec P
  generalize gr h d ν = g at *
  have hz := obs_le s
  have R0 : 0 ≤ (obs s).1 := (sq_nonneg _).trans hz
  obtain ⟨S0, S1⟩ := Sc_bdd (M₂ := M₂) R0
  have mstep : Measurable fun ω : E × E => stepK h σ d κ ν K (s, ω) := measurable_stepK.comp measurable_prodMk_left
  have i1 : Integrable (fun ω => Vc e M₂ (obs (stepK h σ d κ ν K (s, ω)))) (NL E) :=
    integrable_bdd (((contDiff_Vc e M₂).continuous.measurable.comp measurable_obs).comp mstep)
      ⟨1 + e, fun ω => DstarGlue.Vc_bdd e0.le (obs_le _)⟩
  have i2 : Integrable (fun ω => Sc M₂ (obs (stepK h σ d κ ν K (s, ω)))) (NL E) :=
    integrable_bdd (((contDiff_Sc M₂).continuous.measurable.comp measurable_obs).comp mstep) ⟨1, fun ω => by
      obtain ⟨a, b⟩ := Sc_bdd (M₂ := M₂) ((sq_nonneg _).trans (obs_le (stepK h σ d κ ν K (s, ω))))
      rw [abs_of_nonneg a]; exact b⟩
  obtain ⟨m, hm⟩ : ∃ m, m = τ' * (e ^ 2 / 4) := ⟨_, rfl⟩
  have t'0 : 0 ≤ τ' := t0.trans tt
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ e ^ 2 / 4 := by rw [hm]; exact mul_le_of_le_one_left (by positivity) t1
  have eI : ∫ ω, Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E = ∫ ω, Vc e M₂ (obs (stepK h σ d κ ν K (s, ω))) ∂NL E +
      m * ∫ ω, Sc M₂ (obs (stepK h σ d κ ν K (s, ω))) ∂NL E := by
    simp only [Vt, ← hm]
    rw [integral_add i1 (i2.const_mul m), integral_const_mul]
  have w0 : m * Sc M₂ (obs s) ≤ τ * (e ^ 2 / 4) * Sc M₂ (obs s) + h * (1 / a₀ * (e ^ 2 / 4) * Sc M₂ (obs s)) := by
    have k1 : (τ' - τ) * (e ^ 2 / 4 * Sc M₂ (obs s)) ≤ h / a₀ * (e ^ 2 / 4 * Sc M₂ (obs s)) :=
      mul_le_mul_of_nonneg_right t3 (by positivity)
    have k2 : h * (1 / a₀ * (e ^ 2 / 4) * Sc M₂ (obs s)) = h / a₀ * (e ^ 2 / 4 * Sc M₂ (obs s)) := by ring
    rw [k2, hm]; linarith
  have w1 := mul_le_mul_of_nonneg_left F2 m0
  have m2 : m ≤ 1 := m1.trans q1
  have w2 : m * (C₂ * h ^ 2) ≤ C₂ * h ^ 2 := mul_le_of_le_one_left (by positivity) m2
  have w3 : m * (D₂ * (h / d ^ 2)) ≤ D₂ * (h / d ^ 2) := mul_le_of_le_one_left (by positivity) m2
  have h2 : h ^ 2 ≤ h := by nlinarith
  rw [eI]
  constructor
  · have k1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans G1) h0.le
    have k2 : m * (h * fderiv ℝ (Sc M₂) (obs s) (wf (γn + g) (obs s))) ≤ C₂ * h := by
      have a1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans G2) h0.le
      have a2 := mul_le_mul_of_nonneg_left a1 m0
      have a3 : m * (h * C₂) ≤ h * C₂ := mul_le_of_le_one_left (by positivity) m2
      linarith
    have k3 : h * (1 / a₀ * (e ^ 2 / 4) * Sc M₂ (obs s)) ≤ 1 / a₀ * h := by
      have : 1 / a₀ * (e ^ 2 / 4) * Sc M₂ (obs s) ≤ 1 / a₀ * 1 * 1 := by gcongr
      have := mul_le_mul_of_nonneg_left this h0.le; linarith
    have k4 : C₁ * h ^ 2 ≤ C₁ * h := by gcongr
    have k5 : C₂ * h ^ 2 ≤ C₂ * h := by gcongr
    simp only [Vt]; linarith
  · intro hc
    generalize obs s = z at *
    have ne : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.1 < M₂ - 1 := (continuous_fst.tendsto z).eventually (gt_mem_nhds hc)
    have ev1 : Vc e M₂ =ᶠ[𝓝 z] Vb e := by filter_upwards [ne] with y hy using Vc_eq hy.le
    have ev2 : Sc M₂ =ᶠ[𝓝 z] Sb := by filter_upwards [ne] with y hy using Sc_eq hy.le
    have k1 : fderiv ℝ (Vc e M₂) z (wf (γn + g) z) ≤ -Db γn e z := by
      rw [ev1.fderiv_eq]; exact flow_decr hγ e0 e1 g0 g1 R0
    have k2 : fderiv ℝ (Sc M₂) z (wf (γn + g) z) ≤ 4 * (exp (-z.1) * z.2 ^ 2 + exp (-(2 * z.1)) * (z.1 - 1) ^ 2) := by
      rw [ev2.fderiv_eq]; exact flow_Sb R0
    have eS : Sc M₂ z = exp (-(2 * z.1)) * (z.1 - 1) ^ 2 := by rw [Sc_eq hc.le, Sb]; ring
    obtain ⟨A, hA⟩ : ∃ A, A = exp (-z.1) * z.2 ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = exp (-(2 * z.1)) * (z.1 - 1) ^ 2 := ⟨_, rfl⟩
    have A0 : 0 ≤ A := by rw [hA]; positivity
    have B0 : 0 ≤ B := by rw [hB]; positivity
    have eD : Db γn e z = γn * A + e / 2 * B := by rw [Db, hA, hB]; ring
    rw [← hA, ← hB] at k2
    rw [← hB] at eS
    have k3 : m * fderiv ℝ (Sc M₂) z (wf (γn + g) z) ≤ e ^ 2 * (A + B) := by
      have a1 := mul_le_mul_of_nonneg_left k2 m0
      have a2 := mul_le_mul_of_nonneg_right m1 (by positivity : 0 ≤ 4 * (A + B))
      linarith
    have k4 : -Db γn e z + e ^ 2 * (A + B) + 1 / a₀ * (e ^ 2 / 4) * Sc M₂ z ≤ -(1 / 2 * Db γn e z) := by
      rw [eD, eS]
      have a1 := mul_le_mul_of_nonneg_right e2 A0
      have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 e0.le) B0
      have a3 : e * (e * (1 + 1 / (4 * a₀))) * B = e ^ 2 * B + 1 / a₀ * (e ^ 2 / 4) * B := by field_simp
      linarith
    have k5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add k1 k3) (le_refl (1 / a₀ * (e ^ 2 / 4) * Sc M₂ z))) h0.le
    have k6 := mul_le_mul_of_nonneg_left k4 h0.le
    have k7 : 0 ≤ (C₁ + C₂ + 1 / a₀) * h ^ 2 := by positivity
    simp only [Vt]; linarith

end RTS.StepUCore
