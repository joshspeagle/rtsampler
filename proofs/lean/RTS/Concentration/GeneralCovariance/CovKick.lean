import RTS.Concentration.GeneralCovariance.CovNoiseMoments

/-!
# The kick with anisotropic noise (`ass:C`, constants that do not depend on the step)

`near_kickK`: a component of the direction after a kick with the noise `K ζ` has the same mean as for isotropic noise up to
`O(s/D)` and centred moments `O((s/D)^j)` with `s = σ²h²`. The constants depend on the bound `c` of `‖K‖²` only.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.StepUKick

open Sampler NoisyStep DstarSmooth DstarNear DstarMoments DstarKick StepNoise StepUNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
theorem near_kickK {h σ d κ c' : ℝ} {K : E →L[ℝ] E} (N : Ns K c' d) (h0 : 0 < h) (k1 : 1 ≤ κ) (k2 : κ ≤ 3 / 2)
    (hs : σ ^ 2 * h ^ 2 ≤ 1) {Y v : E} (u : Dir E)
    (hv : ‖v‖ ≤ 1) (hY : κ * h * ‖Y‖ ≤ 1) :
    Near (stdGaussian E) (σ ^ 2 * h ^ 2 / d ^ 2) (Kb CK (Gc c'))
      (fun ζ => ⟪v, (KK ((κ * h) • (-Y + (σ / d) • K ζ)) u : E)⟫)
      (skel (κ * h) (κ ^ 2 * (σ ^ 2 * h ^ 2)) ⟪v, (u : E)⟫ ⟪v, Y⟫ ⟪(u : E), Y⟫ (‖Y‖ ^ 2)) := by
  have hd := N.hd
  obtain ⟨l, hl⟩ : ∃ l, l = κ * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = l * (σ / d) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have s0 : 0 ≤ σ ^ 2 * h ^ 2 := by positivity
  have k3 : κ ^ 2 ≤ 9 / 4 := by nlinarith
  have hu := unit_dir u
  rw [← hl] at hY ⊢
  have cs : c ^ 2 * d ^ 2 = κ ^ 2 * (σ ^ 2 * h ^ 2) := by rw [hc, hl]; field_simp
  have cs' : c ^ 2 ≤ 9 / 4 * (σ ^ 2 * h ^ 2 / d ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), cs]; exact mul_le_mul_of_nonneg_right k3 s0
  have iu : |⟪(u : E), Y⟫| ≤ ‖Y‖ := by simpa [hu] using abs_real_inner_le_norm (u : E) Y
  have iv : |⟪v, Y⟫| ≤ ‖Y‖ := (abs_real_inner_le_norm v Y).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have iu2 : ⟪(u : E), Y⟫ ^ 2 ≤ ‖Y‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) iu 2
  have ha := inner_dir_le hv u
  have hb : |-(l * ⟪v, Y⟫)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_pos l0]; exact (mul_le_mul_of_nonneg_left iv l0.le).trans hY
  have hw : (-(l * ⟪(u : E), Y⟫)) ^ 2 ≤ l ^ 2 * ‖Y‖ ^ 2 + κ ^ 2 * (σ ^ 2 * h ^ 2) := by
    have := mul_le_mul_of_nonneg_left iu2 (sq_nonneg l)
    have : 0 ≤ κ ^ 2 * (σ ^ 2 * h ^ 2) := by positivity
    nlinarith
  have hx : l ^ 2 * ‖Y‖ ^ 2 + κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 4 := by
    have h1 : (l * ‖Y‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hY
    have h2 : κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 9 / 4 * 1 := mul_le_mul k3 hs s0 (by norm_num)
    rw [mul_pow] at h1; linarith
  obtain ⟨g0, A₁, A₂, A₃, a1, a2, a3, H⟩ := kick_point.choose_spec.2 _ _ _ _ ha hb hw hx
  change _ ≤ CP at a1 a2 a3 g0
  have C0 := CP_nonneg
  have nW : ‖l • Y‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg l0.le]; exact hY
  have G := GG_momK N hu.le hv nW
  have eW : ∀ ζ : E, l • (-Y + (σ / d) • ζ) = -(l • Y) + c • ζ := fun ζ => by rw [hc, smul_add, smul_neg, smul_smul]
  have w1 : ∀ v' ζ : E, ⟪v', l • (-Y + (σ / d) • ζ)⟫ = -(l * ⟪v', Y⟫) + c * ⟪v', ζ⟫ := fun v' ζ => by
    rw [eW, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right]
  have x1 : ∀ ζ : E, ‖l • (-Y + (σ / d) • ζ)‖ ^ 2 = l ^ 2 * ‖Y‖ ^ 2 + κ ^ 2 * (σ ^ 2 * h ^ 2) +
      (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) := fun ζ => by
    rw [eW, norm_add_sq_real, norm_neg, norm_smul, norm_smul, inner_neg_left, inner_smul_right, mul_pow, mul_pow,
      norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, ← cs]; ring
  obtain ⟨m1, z1⟩ := mean_innerK K (u : E)
  obtain ⟨m2, z2⟩ := mean_innerK K (l • Y)
  obtain ⟨m3, z3⟩ := mean_innerK K v
  obtain ⟨m4, z4⟩ := mean_sqK N.nrm N.hD N.h16
  have j1 : Integrable (fun ζ : E => A₁ * (c * ⟪(u : E), K ζ⟫)) (stdGaussian E) := (m1.const_mul c).const_mul A₁
  have j2' : Integrable (fun ζ : E => -(2 * c) * ⟪l • Y, K ζ⟫) (stdGaussian E) := m2.const_mul _
  have j2'' : Integrable (fun ζ : E => c ^ 2 * (‖K ζ‖ ^ 2 - d ^ 2)) (stdGaussian E) := m4.const_mul _
  have j2 : Integrable (fun ζ : E => A₂ * (-(2 * c) * ⟪l • Y, K ζ⟫ + c ^ 2 * (‖K ζ‖ ^ 2 - d ^ 2))) (stdGaussian E) :=
    (j2'.add j2'').const_mul A₂
  have j3 : Integrable (fun ζ : E => A₃ * (c * ⟪v, K ζ⟫)) (stdGaussian E) := (m3.const_mul c).const_mul A₃
  have j12 : Integrable (fun ζ : E => A₁ * (c * ⟪(u : E), K ζ⟫) + A₂ * (-(2 * c) * ⟪l • Y, K ζ⟫ + c ^ 2 * (‖K ζ‖ ^ 2 - d ^ 2)))
    (stdGaussian E) := j1.add j2
  have mg : Measurable fun ζ : E => l • (-Y + (σ / d) • K ζ) := by fun_prop
  have mf : Measurable fun ζ : E => ⟪v, (KK (l • (-Y + (σ / d) • K ζ)) u : E)⟫ := measurable_inner_dir (measurable_kick mg u) v
  have hGe : ∀ ζ, (c * ⟪(u : E), ζ⟫) ^ 2 + (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (‖ζ‖ ^ 2 - d ^ 2)) ^ 2 + (c * ⟪v, ζ⟫) ^ 2 ≤
      18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) ζ := fun ζ => by
    have e : ‖ζ‖ ^ 2 - d ^ 2 = d * Yn d ζ := by unfold Yn; field_simp
    have h1 : (c ^ 2 * (d * Yn d ζ)) ^ 2 ≤ c ^ 2 * (9 / 4 * Yn d ζ ^ 2) := by
      have : (c ^ 2 * (d * Yn d ζ)) ^ 2 = c ^ 2 * ((c ^ 2 * d ^ 2) * Yn d ζ ^ 2) := by ring
      rw [this, cs]
      have h2 : κ ^ 2 * (σ ^ 2 * h ^ 2) ≤ 9 / 4 := by
        have := mul_le_mul k3 hs s0 (by norm_num : (0 : ℝ) ≤ 9 / 4); linarith
      gcongr
    have h2 : (c * ⟪(u : E), ζ⟫) ^ 2 + (-(2 * c) * ⟪l • Y, ζ⟫ + c ^ 2 * (d * Yn d ζ)) ^ 2 + (c * ⟪v, ζ⟫) ^ 2 ≤
        8 * c ^ 2 * GG d (u : E) v (l • Y) ζ := by
      unfold GG
      have k1 := sq_nonneg (-(2 * c) * ⟪l • Y, ζ⟫ - c ^ 2 * (d * Yn d ζ))
      have k2 := mul_nonneg (sq_nonneg c) (sq_nonneg (Yn d ζ))
      have k3 := mul_nonneg (sq_nonneg c) (sq_nonneg ⟪(u : E), ζ⟫)
      have k4 := mul_nonneg (sq_nonneg c) (sq_nonneg ⟪v, ζ⟫)
      nlinarith
    rw [e]
    refine h2.trans ?_
    have g0 := GG_nonneg d (u : E) v (l • Y) ζ
    have := mul_le_mul_of_nonneg_right cs' g0
    linarith
  have ε0 : 0 ≤ σ ^ 2 * h ^ 2 / d ^ 2 := by positivity
  refine near_of_expand' (L := fun ζ => A₁ * (c * ⟪(u : E), K ζ⟫) + A₂ * (-(2 * c) * ⟪l • Y, K ζ⟫ +
      c ^ 2 * (‖K ζ‖ ^ 2 - d ^ 2)) + A₃ * (c * ⟪v, K ζ⟫)) (G := fun ζ => GG d (u : E) v (l • Y) (K ζ))
      (C := 18 * (CP + 3 * CP ^ 2)) (B := 1 + CP) mf (fun j => (G j).1)
      (fun j => (G j).2) (j12.add j3) ?_ ε0 (by positivity) (by positivity) (fun ζ => ?_) (fun ζ => ?_) fun ζ => ?_
  · rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add j2' j2'', integral_const_mul, integral_const_mul, z1, z2, z3, z4]
    ring
  · exact (abs_sub _ _).trans (add_le_add (inner_dir_le hv _) g0)
  · have q1 := hGe (K ζ)
    have q2 := w1 (u : E) (K ζ)
    have q3 := w1 v (K ζ)
    have q4 := x1 (K ζ)
    obtain ⟨W, hW⟩ : ∃ W, W = l • (-Y + (σ / d) • K ζ) := ⟨_, rfl⟩
    rw [← hW] at q2 q3 q4 ⊢
    have h1 : ⟪(u : E), W⟫ ^ 2 ≤ ‖W‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (u : E) W
      rw [hu, one_mul] at h1
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2 := inner_KK v W u
    rw [q3] at h2
    have key := H ⟪(u : E), W⟫ (‖W‖ ^ 2) (c * ⟪v, K ζ⟫) ⟪v, (KK W u : E)⟫ h1 h2 (inner_dir_le hv _)
    rw [q2, q4, add_sub_cancel_left, add_sub_cancel_left] at key
    refine key.trans ?_
    calc CP * _ ≤ CP * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) (K ζ)) := mul_le_mul_of_nonneg_left (hGe (K ζ)) C0
      _ ≤ _ := by
        have g0 := GG_nonneg d (u : E) v (l • Y) (K ζ)
        have : 0 ≤ 3 * CP ^ 2 * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) (K ζ)) := by positivity
        linarith
  · have q : ∀ x y z : ℝ, (A₁ * x + A₂ * y + A₃ * z) ^ 2 ≤ 3 * CP ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
      have h1 : A₁ ^ 2 ≤ CP ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
      have h2 : A₂ ^ 2 ≤ CP ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
      have h3 : A₃ ^ 2 ≤ CP ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a3 2
      have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
      have k2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
      have k3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg z)
      nlinarith [sq_nonneg (A₁ * x - A₂ * y), sq_nonneg (A₁ * x - A₃ * z), sq_nonneg (A₂ * y - A₃ * z)]
    refine (q _ _ _).trans ?_
    calc 3 * CP ^ 2 * _ ≤ 3 * CP ^ 2 * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) (K ζ)) :=
          mul_le_mul_of_nonneg_left (hGe (K ζ)) (by positivity)
      _ ≤ _ := by
        have g0 := GG_nonneg d (u : E) v (l • Y) (K ζ)
        have : 0 ≤ CP * (18 * (σ ^ 2 * h ^ 2 / d ^ 2) * GG d (u : E) v (l • Y) (K ζ)) := by positivity
        linarith

end RTS.StepUKick
