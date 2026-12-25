import RTS.Directional.MiniBatchStep.MiniBatchChain
import RTS.Dynamics.PolarGaussian.GaussianNormMoments

/-!
# One energy bound for the exact and the mini-batch chains (paper: `lem:poisson`, `thm:minibatch`)

The function `V (x, v) = ‖v + a x‖² + W x` decreases on average along one step of size `h`, up to
errors of order `h²`, a bounded force error and Gaussian noise of variance of order `h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.StepLyap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section gauss

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exponential moment of a quadratic bound. -/
theorem gauss_quad {θ c A : ℝ} (θ0 : 0 ≤ θ) (c0 : 0 ≤ c) (hc : θ * c ≤ 1 / 8) (b : E) {F : E → ℝ}
    (h : ∀ ξ, F ξ ≤ A + ⟪ξ, b⟫ + c * ‖ξ‖ ^ 2) :
    ∫⁻ ξ, ENNReal.ofReal (exp (θ * F ξ)) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (θ * (A + θ * ‖b‖ ^ 2 + 2 * c * Module.finrank ℝ E))) := by
  let D : ℝ := Module.finrank ℝ E
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  let f : E → ℝ≥0∞ := fun ξ => ENNReal.ofReal (exp ⟪ξ, θ • b⟫)
  let g : E → ℝ≥0∞ := fun ξ => ENNReal.ofReal (exp (θ * c * ‖ξ‖ ^ 2))
  have mf : Measurable f := by fun_prop
  have mg : Measurable g := by fun_prop
  have e2 : ∀ x : ℝ, ENNReal.ofReal (exp x) ^ (2 : ℝ) = ENNReal.ofReal (exp (2 * x)) := fun x => by
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_comm]
  have e3 : ∀ x : ℝ, ENNReal.ofReal (exp x) ^ (1 / 2 : ℝ) = ENNReal.ofReal (exp (x / 2)) := fun x => by
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]; congr 2; ring
  have i1 : ∫⁻ ξ, f ξ ^ (2 : ℝ) ∂stdGaussian E = ENNReal.ofReal (exp (2 * (θ ^ 2 * ‖b‖ ^ 2))) := by
    simp only [f, e2]
    have := ShiftedNoise.lintegral_exp_inner (E := E) ((2 : ℝ) • θ • b)
    simp only [inner_smul_right] at this ⊢
    rw [this, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    congr 2; ring
  have i2 : ∫⁻ ξ, g ξ ^ (2 : ℝ) ∂stdGaussian E ≤ ENNReal.ofReal (exp (2 * (2 * θ * c * D))) := by
    simp only [g, e2]
    have ht : 2 * (θ * c) < 1 / 2 := by linarith
    have := NoiseMoments.lintegral_exp_sq (E := E) ht
    simp only [mul_assoc] at this ⊢
    rw [this]
    refine ENNReal.ofReal_le_ofReal ?_
    have x0 : 0 ≤ θ * c := mul_nonneg θ0 c0
    obtain ⟨x, hx⟩ : ∃ x, x = 2 * (2 * (θ * c)) := ⟨_, rfl⟩
    have lo : exp (-(2 * x)) ≤ 1 - x := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
      refine le_trans ?_ (add_one_le_exp (2 * x))
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [← hx, show -(↑(Module.finrank ℝ E) / 2 : ℝ) = -(D / 2) from rfl]
    calc (1 - x) ^ (-(D / 2)) ≤ exp (-(2 * x)) ^ (-(D / 2)) :=
          rpow_le_rpow_of_nonpos (exp_pos _) lo (by linarith)
      _ = _ := by rw [← exp_mul]; congr 1; rw [hx]; ring
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (exp (θ * A)) * (f * g) ξ ∂stdGaussian E := by
        refine lintegral_mono fun ξ => ?_
        simp only [Pi.mul_apply, f, g]
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
        rw [inner_smul_right]
        have := mul_le_mul_of_nonneg_left (h ξ) θ0
        linarith
    _ = ENNReal.ofReal (exp (θ * A)) * ∫⁻ ξ, (f * g) ξ ∂stdGaussian E := lintegral_const_mul _ (mf.mul mg)
    _ ≤ ENNReal.ofReal (exp (θ * A)) * ((∫⁻ ξ, f ξ ^ (2 : ℝ) ∂stdGaussian E) ^ (1 / 2 : ℝ) *
          (∫⁻ ξ, g ξ ^ (2 : ℝ) ∂stdGaussian E) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ (Real.HolderConjugate.two_two) mf.aemeasurable mg.aemeasurable
    _ ≤ ENNReal.ofReal (exp (θ * A)) * (ENNReal.ofReal (exp (θ ^ 2 * ‖b‖ ^ 2)) *
          ENNReal.ofReal (exp (2 * θ * c * D))) := by
        gcongr
        · rw [i1, e3]; exact le_of_eq (by congr 2; ring)
        · refine (ENNReal.rpow_le_rpow i2 (by norm_num)).trans ?_
          rw [e3]; exact le_of_eq (by congr 2; ring)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
        congr 2; simp only [D]; ring

end gauss

/-- The energy. -/
noncomputable def Vq (a : ℝ) (W : E → ℝ) (z : E × E) : ℝ := ‖z.2 + a • z.1‖ ^ 2 + W z.1

/-- The energy decreases along the flow with friction, and controls the velocity and the forces. -/
structure Conf (s g : E → E) (W : E → ℝ) (γ a κ K L C : ℝ) : Prop where
  γ0 : 0 < γ
  a0 : 0 ≤ a
  κ0 : 0 < κ
  K0 : 0 ≤ K
  L0 : 0 ≤ L
  C0 : 0 ≤ C
  W0 : ∀ x, 0 ≤ W x
  Wc : Continuous W
  tay : ∀ x d, W (x + d) ≤ W x + ⟪d, g x⟫ + L * ‖d‖ ^ 2
  bv : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ C * (1 + Vq a W z)
  bs : ∀ z : E × E, ‖s z.1‖ ^ 2 ≤ C * (1 + Vq a W z)
  bg : ∀ z : E × E, ‖g z.1‖ ^ 2 ≤ C * (1 + Vq a W z)
  diss : ∀ z : E × E, 2 * ⟪z.2 + a • z.1, s z.1 - γ • z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤ -κ * Vq a W z + K

variable {s g : E → E} {W : E → ℝ} {γ a κ K L C : ℝ}

theorem Vq_nonneg (H : Conf s g W γ a κ K L C) (z : E × E) : 0 ≤ Vq a W z :=
  add_nonneg (sq_nonneg _) (H.W0 _)

theorem Vq_cont (H : Conf s g W γ a κ K L C) : Continuous (Vq a W : E × E → ℝ) := by
  have := H.Wc
  unfold Vq; fun_prop

/-- The energy at a shifted point. -/
theorem Vq_slow (H : Conf s g W γ a κ K L C) : ∃ Cv, 0 ≤ Cv ∧
    ∀ z w : E × E, Vq a W (z + w) ≤ 2 * Vq a W z + Cv * (1 + ‖w‖ ^ 2) := by
  have a0 := H.a0
  have C0 := H.C0
  have L0 := H.L0
  refine ⟨2 * (1 + a) ^ 2 + 1 + C + L, by positivity, fun z w => ?_⟩
  have V0 := Vq_nonneg H z
  have w1 := norm_fst_le w
  have w2 := norm_snd_le w
  have n0 := norm_nonneg w
  have t := H.tay z.1 w.1
  have g0 := H.bg z
  have ig := real_inner_le_norm w.1 (g z.1)
  have d1 : ‖w.2 + a • w.1‖ ≤ (1 + a) * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0]
    nlinarith [mul_le_mul_of_nonneg_left w1 a0]
  have e : (z + w).2 + a • (z + w).1 = (z.2 + a • z.1) + (w.2 + a • w.1) := by
    simp only [Prod.fst_add, Prod.snd_add]; module
  have s1 : ‖(z.2 + a • z.1) + (w.2 + a • w.1)‖ ^ 2 ≤ 2 * ‖z.2 + a • z.1‖ ^ 2 + 2 * ((1 + a) * ‖w‖) ^ 2 := by
    calc _ ≤ (‖z.2 + a • z.1‖ + (1 + a) * ‖w‖) ^ 2 := by
          gcongr; exact (norm_add_le _ _).trans (by linarith)
      _ ≤ _ := by nlinarith [sq_nonneg (‖z.2 + a • z.1‖ - (1 + a) * ‖w‖)]
  have w3 : ‖w.1‖ ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  -- the cross term
  have cr : ‖w.1‖ * ‖g z.1‖ ≤ W z.1 + ‖z.2 + a • z.1‖ ^ 2 * 0 + (1 + C) * (1 + ‖w‖ ^ 2) := by
    -- take the velocity that makes the first part vanish
    have g1 : ‖g z.1‖ ^ 2 ≤ C * (1 + W z.1) := by
      have := H.bg (z.1, -(a • z.1))
      simpa [Vq] using this
    have W0 := H.W0 z.1
    have am : ‖w.1‖ * ‖g z.1‖ ≤ (‖g z.1‖ ^ 2 / (C + 1) + (C + 1) * ‖w.1‖ ^ 2) := by
      have : 0 < C + 1 := by linarith
      rw [← sub_nonneg]
      have : ‖g z.1‖ ^ 2 / (C + 1) + (C + 1) * ‖w.1‖ ^ 2 - ‖w.1‖ * ‖g z.1‖ =
        (‖g z.1‖ ^ 2 + ((C + 1) * ‖w.1‖) ^ 2 - (C + 1) * ‖w.1‖ * ‖g z.1‖) / (C + 1) := by field_simp
      rw [this]
      apply div_nonneg _ (by linarith)
      nlinarith [sq_nonneg (‖g z.1‖ - (C + 1) * ‖w.1‖), sq_nonneg (‖g z.1‖ + (C + 1) * ‖w.1‖)]
    have g2 : ‖g z.1‖ ^ 2 / (C + 1) ≤ 1 + W z.1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  simp only [Vq] at V0 ⊢
  rw [e]
  have : (z + w).1 = z.1 + w.1 := rfl
  rw [this]
  have L1 : L * ‖w.1‖ ^ 2 ≤ L * ‖w‖ ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖w‖), sq_nonneg (1 + a)]

set_option maxHeartbeats 1000000 in
/-- **The energy after one step** is at most a quadratic function of the noise. -/
theorem step_bound (H : Conf s g W γ a κ K L C) {R : ℝ} (R0 : 0 ≤ R) : ∃ N, 0 ≤ N ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ (z : E × E) (e rx rv : E) (σ t : ℝ), ‖e‖ ≤ R →
      ‖rx‖ ≤ R * h ^ 2 * √(1 + Vq a W z) → ‖rv‖ ≤ R * h ^ 2 * √(1 + Vq a W z) → 0 ≤ σ → σ ^ 2 ≤ 2 * γ * h →
      0 ≤ t → t ≤ 1 → ∃ (A c : ℝ) (b : E),
        A ≤ Vq a W z + h * (-(κ / 2) * Vq a W z + N) + N * h ^ 2 * (1 + Vq a W z) ∧
        ‖b‖ ^ 2 ≤ N * h * (1 + Vq a W z) ∧ 0 ≤ c ∧ c ≤ N * h ∧ ∀ ξ : E,
          Vq a W (z.1 + h • z.2 + rx + (h * t * σ) • ξ, z.2 + h • (s z.1 - γ • z.2 + e) + rv + σ • ξ) ≤
            A + ⟪ξ, b⟫ + c * ‖ξ‖ ^ 2 := by
  have γ0 := H.γ0
  have a0 := H.a0
  have κ0 := H.κ0
  have K0 := H.K0
  have L0 := H.L0
  have C0 := H.C0
  let M := 1 + C
  have M0 : 0 ≤ M := by positivity
  let N₁ := (1 + γ + a) * M + R + (1 + a) * R
  have N10 : 0 ≤ N₁ := by positivity
  let N₂ := 2 * (1 + a) * R + R * M + N₁ ^ 2 + L * (M + R) ^ 2
  have N20 : 0 ≤ N₂ := by positivity
  let N₃ := 2 * (1 + a) * (1 + N₁) + M + 2 * L * (M + R)
  have N30 : 0 ≤ N₃ := by positivity
  let N₄ := K + 2 * R ^ 2 / κ
  have N40 : 0 ≤ N₄ := by positivity
  let N₅ := 2 * γ * ((1 + a) ^ 2 + L)
  have N50 : 0 ≤ N₅ := by positivity
  have N60 : 0 ≤ 2 * γ * N₃ ^ 2 := by positivity
  refine ⟨N₂ + 2 * γ * N₃ ^ 2 + N₄ + N₅, by positivity, fun h h0 h1 z e rx rv σ t he hrx hrv σ0 hσ t0 t1 => ?_⟩
  have V0 := Vq_nonneg H z
  obtain ⟨V, hV⟩ : ∃ V, V = Vq a W z := ⟨_, rfl⟩
  rw [← hV] at V0 hrx hrv ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 + V) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; exact sqrt_nonneg _
  have q2 : q ^ 2 = 1 + V := by rw [hq]; exact sq_sqrt (by linarith)
  have q1 : 1 ≤ q := by nlinarith
  rw [← hq] at hrx hrv
  have h2 : h ^ 2 ≤ h := by nlinarith
  have toq : ∀ {y : E}, ‖y‖ ^ 2 ≤ C * (1 + Vq a W z) → ‖y‖ ≤ M * q := fun {y} hy => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [← hV, ← q2] at hy
    refine hy.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by simp only [M]; nlinarith) (sq_nonneg q)
  have nv := toq (H.bv z)
  have ns := toq (H.bs z)
  have ng := toq (H.bg z)
  obtain ⟨p, hp⟩ : ∃ p, p = z.2 + a • z.1 := ⟨_, rfl⟩
  have pV : ‖p‖ ^ 2 ≤ V := by rw [hp, hV, Vq]; linarith [H.W0 z.1]
  have np : ‖p‖ ≤ q := abs_le_of_sq_le_sq' (by linarith) q0 |>.2
  obtain ⟨F, hF⟩ : ∃ F, F = s z.1 - γ • z.2 + a • z.2 := ⟨_, rfl⟩
  have nF : ‖F‖ ≤ (1 + γ + a) * M * q := by
    rw [hF]
    have x1 := norm_add_le (s z.1 - γ • z.2) (a • z.2)
    have x2 := norm_sub_le (s z.1) (γ • z.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0] at x1
    rw [norm_smul γ, Real.norm_eq_abs, abs_of_pos γ0] at x2
    have x3 := mul_le_mul_of_nonneg_left nv a0
    have x4 := mul_le_mul_of_nonneg_left nv γ0.le
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = rv + a • rx := ⟨_, rfl⟩
  have nr : ‖r‖ ≤ (1 + a) * R * h ^ 2 * q := by
    rw [hr]
    have x1 := norm_add_le rv (a • rx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0] at x1
    have x3 := mul_le_mul_of_nonneg_left hrx a0
    linarith
  obtain ⟨d, hd⟩ : ∃ d, d = h • F + h • e + r := ⟨_, rfl⟩
  have nd : ‖d‖ ≤ h * N₁ * q := by
    rw [hd]
    have x1 := norm_add₃_le (a := h • F) (b := h • e) (c := r)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos h0] at x1
    have x2 := mul_le_mul_of_nonneg_left nF h0.le
    have x3 : h * ‖e‖ ≤ h * (R * q) := by gcongr; nlinarith
    have x4 : (1 + a) * R * h ^ 2 * q ≤ (1 + a) * R * h * q := by gcongr
    simp only [N₁]; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = h • z.2 + rx := ⟨_, rfl⟩
  have nD : ‖D‖ ≤ h * (M + R) * q := by
    rw [hD]
    have x1 := norm_add_le (h • z.2) rx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0] at x1
    have x2 := mul_le_mul_of_nonneg_left nv h0.le
    have x4 : R * h ^ 2 * q ≤ R * h * q := by gcongr
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = σ * (1 + a * (h * t)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = h * t * σ := ⟨_, rfl⟩
  have ht1 : h * t ≤ 1 := by nlinarith
  have ht0 : 0 ≤ h * t := by positivity
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have τ1 : τ ≤ σ * (1 + a) := by rw [hτ]; gcongr; nlinarith
  have m1 : m ≤ σ := by rw [hm]; exact mul_le_of_le_one_left σ0 ht1
  refine ⟨V + 2 * ⟪p, d⟫ + ‖d‖ ^ 2 + ⟪D, g z.1⟫ + L * ‖D‖ ^ 2, τ ^ 2 + L * m ^ 2,
    (2 * τ) • (p + d) + m • g z.1 + (2 * L * m) • D, ?_, ?_, by positivity, ?_, fun ξ => ?_⟩
  · have ds := H.diss z
    rw [← hp, ← hF, ← hV] at ds
    have e1 : 2 * ⟪p, d⟫ + ⟪D, g z.1⟫ = h * (2 * ⟪p, F⟫ + ⟪z.2, g z.1⟫) + 2 * h * ⟪p, e⟫ + 2 * ⟪p, r⟫ +
        ⟪rx, g z.1⟫ := by
      rw [hd, hD]; simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]; ring
    have x1 : 2 * ⟪p, e⟫ ≤ κ / 2 * V + 2 * R ^ 2 / κ := by
      have i := real_inner_le_norm p e
      have j : ‖p‖ * ‖e‖ ≤ ‖p‖ * R := by gcongr
      have k : 2 * (‖p‖ * R) ≤ κ / 2 * ‖p‖ ^ 2 + 2 * R ^ 2 / κ := by
        have : κ / 2 * ‖p‖ ^ 2 + 2 * R ^ 2 / κ - 2 * (‖p‖ * R) = (κ * ‖p‖ - 2 * R) ^ 2 / (2 * κ) := by
          field_simp; ring
        have := this ▸ (by positivity : 0 ≤ (κ * ‖p‖ - 2 * R) ^ 2 / (2 * κ))
        linarith
      have l := mul_le_mul_of_nonneg_left pV (by positivity : 0 ≤ κ / 2)
      linarith
    have x2 : ⟪p, r⟫ ≤ (1 + a) * R * h ^ 2 * q ^ 2 := by
      calc _ ≤ ‖p‖ * ‖r‖ := real_inner_le_norm _ _
        _ ≤ q * ((1 + a) * R * h ^ 2 * q) := by gcongr
        _ = _ := by ring
    have x3 : ⟪rx, g z.1⟫ ≤ R * M * h ^ 2 * q ^ 2 := by
      calc _ ≤ ‖rx‖ * ‖g z.1‖ := real_inner_le_norm _ _
        _ ≤ (R * h ^ 2 * q) * (M * q) := by gcongr
        _ = _ := by ring
    have x4 : ‖d‖ ^ 2 ≤ N₁ ^ 2 * h ^ 2 * q ^ 2 := by
      calc _ ≤ (h * N₁ * q) ^ 2 := by gcongr
        _ = _ := by ring
    have x5 : L * ‖D‖ ^ 2 ≤ L * (M + R) ^ 2 * h ^ 2 * q ^ 2 := by
      calc _ ≤ L * (h * (M + R) * q) ^ 2 := by gcongr
        _ = _ := by ring
    have y1 := mul_le_mul_of_nonneg_left ds h0.le
    have y2 := mul_le_mul_of_nonneg_left x1 h0.le
    have key : V + 2 * ⟪p, d⟫ + ‖d‖ ^ 2 + ⟪D, g z.1⟫ + L * ‖D‖ ^ 2 ≤
        V + h * (-(κ / 2) * V + N₄) + N₂ * h ^ 2 * q ^ 2 := by
      simp only [N₂, N₄]; linarith
    refine key.trans ?_
    have z1 : h * N₄ ≤ h * (N₂ + 2 * γ * N₃ ^ 2 + N₄ + N₅) := by gcongr; linarith
    have z2 : N₂ * h ^ 2 * q ^ 2 ≤ (N₂ + 2 * γ * N₃ ^ 2 + N₄ + N₅) * h ^ 2 * q ^ 2 := by gcongr; linarith
    rw [← q2]; linarith
  · have nb : ‖(2 * τ) • (p + d) + m • g z.1 + (2 * L * m) • D‖ ≤ σ * N₃ * q := by
      have x1 := norm_add₃_le (a := (2 * τ) • (p + d)) (b := m • g z.1) (c := (2 * L * m) • D)
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 2 * τ), abs_of_nonneg m0, abs_of_nonneg (by positivity : 0 ≤ 2 * L * m)] at x1
      have x2 : ‖p + d‖ ≤ (1 + N₁) * q := by
        have : h * N₁ * q ≤ 1 * N₁ * q := by gcongr
        linarith [norm_add_le p d]
      have x3 : 2 * τ * ‖p + d‖ ≤ 2 * (σ * (1 + a)) * ((1 + N₁) * q) := by gcongr
      have x4 : m * ‖g z.1‖ ≤ σ * (M * q) := by gcongr
      have x5 : 2 * L * m * ‖D‖ ≤ 2 * L * σ * (1 * (M + R) * q) := by
        gcongr; exact nD.trans (by gcongr)
      simp only [N₃]; linarith
    calc _ ≤ (σ * N₃ * q) ^ 2 := by gcongr
      _ = σ ^ 2 * (N₃ ^ 2 * q ^ 2) := by ring
      _ ≤ 2 * γ * h * (N₃ ^ 2 * q ^ 2) := by gcongr
      _ = 2 * γ * N₃ ^ 2 * h * (1 + V) := by rw [q2]; ring
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ (σ * (1 + a)) ^ 2 + L * σ ^ 2 := by gcongr
      _ = σ ^ 2 * ((1 + a) ^ 2 + L) := by ring
      _ ≤ 2 * γ * h * ((1 + a) ^ 2 + L) := by gcongr
      _ = N₅ * h := by simp only [N₅]; ring
      _ ≤ _ := by gcongr; linarith
  · have e1 : z.2 + h • (s z.1 - γ • z.2 + e) + rv + σ • ξ +
        a • (z.1 + h • z.2 + rx + (h * t * σ) • ξ) = p + d + τ • ξ := by
      rw [hp, hd, hF, hr, hτ]; module
    have e2 : z.1 + h • z.2 + rx + (h * t * σ) • ξ = z.1 + (D + m • ξ) := by rw [hD, hm]; module
    have ty := H.tay z.1 (D + m • ξ)
    have Vz : V = ‖p‖ ^ 2 + W z.1 := by rw [hV, hp, Vq]
    have n1 : ‖p + d + τ • ξ‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, d⟫ + ‖d‖ ^ 2 + 2 * τ * ⟪ξ, p + d⟫ + τ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_add_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right,
        real_inner_comm ξ (p + d)]; ring
    have n2 : ‖D + m • ξ‖ ^ 2 = ‖D‖ ^ 2 + 2 * m * ⟪ξ, D⟫ + m ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right, real_inner_comm]; ring
    simp only [Vq]
    rw [e1, e2, n1]
    rw [n2, inner_add_left, inner_smul_left, conj_trivial] at ty
    simp only [inner_add_right, inner_smul_right] at ty ⊢
    rw [Vz]; linarith

/-- **The exponential moment of the energy contracts**, uniformly in small steps. -/
theorem step_lyap [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (H : Conf s g W γ a κ K L C) {R : ℝ}
    (R0 : 0 ≤ R) : ∃ κ' K' θ₀ h₁ : ℝ, 0 < κ' ∧ κ' ≤ 1 ∧ 0 ≤ K' ∧ 0 < θ₀ ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₁ → ∀ θ, 0 ≤ θ → θ ≤ θ₀ → ∀ (z : E × E) (e rx rv : E) (σ t : ℝ), ‖e‖ ≤ R →
      ‖rx‖ ≤ R * h ^ 2 * √(1 + Vq a W z) → ‖rv‖ ≤ R * h ^ 2 * √(1 + Vq a W z) → 0 ≤ σ → σ ^ 2 ≤ 2 * γ * h →
      0 ≤ t → t ≤ 1 → ∫⁻ ξ, ENNReal.ofReal (exp (θ * Vq a W (z.1 + h • z.2 + rx + (h * t * σ) • ξ,
        z.2 + h • (s z.1 - γ • z.2 + e) + rv + σ • ξ))) ∂stdGaussian E ≤
          ENNReal.ofReal (exp (θ * ((1 - κ' * h) * Vq a W z + K' * h))) := by
  obtain ⟨N, N0, hN⟩ := step_bound H R0
  have κ0 := H.κ0
  let D : ℝ := Module.finrank ℝ E
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have N1 : 0 < N + 1 := by linarith
  have x0 : 0 < κ / 8 / (N + 1) := by positivity
  refine ⟨min (κ / 4) 1, N + κ / 4 + 2 * N * D, min (κ / 8 / (N + 1)) (1 / 8 / (N + 1)), min 1 (κ / 8 / (N + 1)),
    by positivity, min_le_right _ _, by positivity, by positivity, by positivity, min_le_left _ _,
    fun h h0 h1 θ θ0 θ1 z e rx rv σ t he hrx hrv σ0 hσ t0 t1 => ?_⟩
  have hh := h1.trans (min_le_left _ _)
  have V0 := Vq_nonneg H z
  obtain ⟨A, c, b, hA, hb, c0, hc, F⟩ := hN h h0 hh z e rx rv σ t he hrx hrv σ0 hσ t0 t1
  obtain ⟨V, hV⟩ : ∃ V, V = Vq a W z := ⟨_, rfl⟩
  rw [← hV] at hA hb V0 ⊢
  have a1 : N * h ≤ κ / 8 := by
    have := (le_div_iff₀ N1).mp (h1.trans (min_le_right _ _)); nlinarith
  have a2 : N * θ ≤ κ / 8 := by
    have := (le_div_iff₀ N1).mp (θ1.trans (min_le_left _ _)); nlinarith
  have a3 : N * θ ≤ 1 / 8 := by
    have := (le_div_iff₀ N1).mp (θ1.trans (min_le_right _ _)); nlinarith
  have a4 : θ * c ≤ 1 / 8 := by
    calc θ * c ≤ θ * (N * h) := by gcongr
      _ ≤ θ * (N * 1) := by gcongr
      _ ≤ _ := by linarith
  refine (gauss_quad θ0 c0 a4 b F).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  refine mul_le_mul_of_nonneg_left ?_ θ0
  have b1 : θ * ‖b‖ ^ 2 ≤ κ / 8 * h * (1 + V) := by
    calc _ ≤ θ * (N * h * (1 + V)) := by gcongr
      _ = N * θ * (h * (1 + V)) := by ring
      _ ≤ κ / 8 * (h * (1 + V)) := by gcongr
      _ = _ := by ring
  have b2 : N * h ^ 2 * (1 + V) ≤ κ / 8 * h * (1 + V) := by
    calc _ = N * h * (h * (1 + V)) := by ring
      _ ≤ κ / 8 * (h * (1 + V)) := by gcongr
      _ = _ := by ring
  have b3 : 2 * c * D ≤ 2 * (N * h) * D := by gcongr
  have b4 : min (κ / 4) 1 * (h * V) ≤ κ / 4 * (h * V) := by gcongr; exact min_le_left _ _
  change A + θ * ‖b‖ ^ 2 + 2 * c * D ≤ _
  linarith

end RTS.StepLyap
