import RTS.Concentration.UniformStep.UniformKickRefresh

/-!
# Preparations for one step of `(R, Q)` near the limit map (`lem:unif-step`, used for `thm:uniform`)

`Near.affine`, `Near.shift`: rules for the means and the centred moments. `Reg`: bounds for the parameters of a member of the family.
`skel_pert`: the step without noise under small changes. The step itself is `near_obsK` in `CovObservables`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarState

open Sampler NoisyStep DstarSmooth DstarNear DstarMoments DstarKick StepMoments StepDrift LyapunovStep

/-! ### Two more stability properties of `Near` -/

section near
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem Near.affine [IsProbabilityMeasure P] {f : Ω → ℝ} {a ε C c : ℝ} {K : ℕ → ℝ} (h : Near P ε K f a) (b : ℝ)
    (hc : |c| ≤ C) : Near P ε (Kc C K) (fun ω => b + c * f ω) (b + c * a) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans hc
  refine h.comp ((h.meas.const_mul c).const_add b) (m := c) hc (fun ω => ?_) fun ω => ?_
  · rw [show b + c * f ω - (b + c * a) - c * (f ω - a) = 0 by ring, abs_zero]; positivity
  · rw [show b + c * f ω - (b + c * a) = c * (f ω - a) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

noncomputable def Kt (C : ℝ) (K : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then K 0 + C else 4 ^ j * (K j + C ^ (2 * j))

theorem Near.shift [IsProbabilityMeasure P] {f : Ω → ℝ} {a b ε C : ℝ} {K : ℕ → ℝ} (h : Near P ε K f a) (ε0 : 0 ≤ ε)
    (ε1 : ε ≤ 1) (hab : |a - b| ≤ C * ε) : Near P ε (Kt C K) f b := by
  refine ⟨h.meas, h.bdd, ?_, fun j hj => ?_⟩
  · have := abs_sub_le (∫ ω, f ω ∂P) a b
    have := h.mean
    simp only [Kt, ↓reduceIte]; linarith
  · have i1 := h.integrable_pow (2 * j)
    have p1 : (a - b) ^ (2 * j) ≤ C ^ (2 * j) * ε ^ j := by
      have k := pow_le_pow_left₀ (abs_nonneg _) hab (2 * j)
      rw [pow_mul, sq_abs, ← pow_mul, mul_pow, pow_mul ε] at k
      refine k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ j) (by rw [pow_mul]; positivity))
      nlinarith
    calc ∫ ω, (f ω - b) ^ (2 * j) ∂P ≤ ∫ ω, 4 ^ j * ((f ω - a) ^ (2 * j) + (a - b) ^ (2 * j)) ∂P := by
          refine integral_mono (integrable_bdd ((h.meas.sub_const b).pow_const _) (bdd_pow h.bdd _))
            ((i1.add (integrable_const _)).const_mul _) fun ω => ?_
          have := pow_two_mul_add (f ω - a) (a - b) j
          rwa [sub_add_sub_cancel] at this
      _ = 4 ^ j * (∫ ω, (f ω - a) ^ (2 * j) ∂P + (a - b) ^ (2 * j)) := by
          rw [integral_const_mul, integral_add i1 (integrable_const _)]; simp
      _ ≤ 4 ^ j * (K j * ε ^ j + C ^ (2 * j) * ε ^ j) := by gcongr; exact h.mom j hj
      _ = _ := by simp only [Kt, if_neg hj]; ring

end near

/-! ### The family -/

/-- One member of the family at friction scaling: `σ²h = 2γₙ` and a refresh factor of at least `1 - Γh`. -/
structure Reg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γn Γ h σ d κ ν : ℝ) : Prop where
  par : Par E h σ (ν ^ 2 * d ^ 2) d κ ν
  hs : σ ^ 2 * h = 2 * γn
  href : 1 - Γ * h ≤ 1 / √(1 + ν ^ 2 * d ^ 2)

section reg
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γn Γ h σ d κ ν : ℝ}

theorem Reg.s_eq (P : Reg E γn Γ h σ d κ ν) : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [← P.hs]; ring

theorem Reg.gn (P : Reg E γn Γ h σ d κ ν) : 0 < γn := by
  have := P.hs; have := mul_pos (pow_pos P.par.hσ 2) P.par.h0; linarith

theorem Reg.d16 (P : Reg E γn Γ h σ d κ ν) : 16 ≤ d ^ 2 := by rw [P.par.hD]; exact_mod_cast P.par.h16

theorem Reg.dpos (P : Reg E γn Γ h σ d κ ν) : 0 < d := by
  refine lt_of_le_of_ne P.par.hd fun h => ?_
  have := P.d16; rw [← h] at this; norm_num at this

theorem Reg.kap (P : Reg E γn Γ h σ d κ ν) : 1 ≤ κ ∧ κ - 1 ≤ 2 / d ^ 2 ∧ κ ≤ 3 / 2 := by
  have h16 := P.d16
  have p : 0 < d ^ 2 - 1 := by linarith
  have e : κ - 1 = 1 / (d ^ 2 - 1) := by rw [P.par.hκ]; field_simp; ring
  have h1 : κ - 1 ≤ 2 / d ^ 2 := by
    rw [e, div_le_div_iff₀ p (by linarith)]; linarith
  have h2 : 2 / d ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h3 : 0 ≤ κ - 1 := by rw [e]; positivity
  exact ⟨by linarith, h1, by linarith⟩

theorem Reg.T_le (P : Reg E γn Γ h σ d κ ν) (hh : Γ * h ≤ 1 / 2) : ν ^ 2 * d ^ 2 ≤ 6 * (Γ * h) := by
  have T0 : 0 ≤ ν ^ 2 * d ^ 2 := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ν ^ 2 * d ^ 2 := ⟨_, rfl⟩
  have H := P.href
  rw [← hT] at H T0 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 + T) := ⟨_, rfl⟩
  have s1 : 1 ≤ s := by rw [hs]; exact one_le_sqrt.mpr (by linarith)
  have s2 : s ^ 2 = 1 + T := by rw [hs]; exact sq_sqrt (by linarith)
  rw [← hs] at H
  generalize Γ * h = x at *
  have x0 : 0 ≤ x := by
    have : 1 / s ≤ 1 := (div_le_one (by linarith)).mpr s1
    linarith
  have h1 : (1 - x) * s ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at H
  have h2 : ((1 - x) * s) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) h1
  have h3 : 0 ≤ x * ((1 - 2 * x) * (4 - 3 * x)) := mul_nonneg x0 (mul_nonneg (by linarith) (by linarith))
  have h4 : 0 < (1 - x) ^ 2 := pow_pos (by linarith) 2
  have h5 : (1 + T) * (1 - x) ^ 2 ≤ (1 + 6 * x) * (1 - x) ^ 2 := by rw [mul_pow, s2] at h2; nlinarith
  linarith [le_of_mul_le_mul_right h5 h4]

theorem Reg.nu_le (P : Reg E γn Γ h σ d κ ν) (hh : Γ * h ≤ 1 / 2) : ν ^ 2 ≤ 6 * Γ * (h / d ^ 2) := by
  have d0 := P.dpos
  have := P.T_le hh
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith

theorem Reg.eps_le (P : Reg E γn Γ h σ d κ ν) (h1 : h ≤ 1) : 0 ≤ h / d ^ 2 ∧ h / d ^ 2 ≤ 1 := by
  have := P.par.h0
  have := P.d16
  exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

theorem Reg.rho (P : Reg E γn Γ h σ d κ ν) : 0 < 1 / √(1 + ν ^ 2 * d ^ 2) ∧ 1 / √(1 + ν ^ 2 * d ^ 2) ≤ 1 := by
  have T0 : 0 ≤ ν ^ 2 * d ^ 2 := by positivity
  have s1 : 1 ≤ √(1 + ν ^ 2 * d ^ 2) := one_le_sqrt.mpr (by linarith)
  exact ⟨by positivity, (div_le_one (by linarith)).mpr s1⟩

end reg

/-! ### The skeleton is the limit map up to `O(h/D)` -/

theorem skel_ee {h s R Q : ℝ} (h0 : 0 < h) (hs : 0 < s) (hR : Q ^ 2 ≤ R) :
    skel h s (pp h Q) (rr h R Q) (pp h Q) (rr h R Q) = ee h s R Q := by
  have e0 := rr_sub h R Q
  have r0 : 0 ≤ rr h R Q := by nlinarith [sq_nonneg (pp h Q)]
  have x0 : 0 < xx h s R Q := by unfold xx; positivity
  have ex : h ^ 2 * rr h R Q + s = xx h s R Q := rfl
  have hw : (-(h * pp h Q)) ^ 2 ≤ xx h s R Q := by
    rw [← ex]; nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hR), mul_pow h (pp h Q) 2]
  have z0 := Zt_pos hw
  have eZ : ZZ h s R Q = Zt (-(h * pp h Q)) (xx h s R Q) := by
    rw [Zt, S_one x0, S_two x0, ZZ, a2]; field_simp; ring
  rw [skel, ex, At, Bt, ee, eZ, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', S_one x0, S_two x0]
  field_simp
  rw [Zt, S_one x0, S_two x0, ← ex]
  have e1 : R - Q ^ 2 = rr h R Q - pp h Q ^ 2 := e0.symm
  rw [e1]; ring

set_option maxHeartbeats 1000000 in
theorem skel_pert {M g : ℝ} (hM : 0 ≤ M) (hg : 0 ≤ g) : ∃ C, 0 ≤ C ∧ ∀ κ h s p r δ : ℝ, 1 ≤ κ → κ ≤ 3 / 2 → κ - 1 ≤ δ → δ ≤ 1 →
    0 ≤ h → h ≤ 1 → 0 ≤ s → s ≤ g * h → p ^ 2 ≤ r → r ≤ M ^ 2 → (κ * h) ^ 2 * r + κ ^ 2 * s ≤ 5 →
      |skel (κ * h) (κ ^ 2 * s) p r p r - skel h s p r p r| ≤ C * (δ * h) := by
  obtain ⟨C, C1, H⟩ := expand_AB 5
  have C0 : 0 ≤ C := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = 5 / 2 * (M ^ 2 + g) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = C * (M + G + M ^ 2 + G ^ 2) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨M * B + M ^ 2 * C + M ^ 2 * B, by positivity, fun κ h s p r δ k1 k2 k3 d1 h0 h1 s0 s1 hp hr hx => ?_⟩
  have δ0 : 0 ≤ δ := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = δ * h := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 1 := by rw [hq]; exact mul_le_one₀ d1 h0 h1
  have r0 : 0 ≤ r := (sq_nonneg p).trans hp
  have pM : |p| ≤ M := abs_le_of_sq_le_sq (hp.trans hr) hM
  have k0 : 0 ≤ κ - 1 := by linarith
  have w1 : (-(h * p)) ^ 2 ≤ h ^ 2 * r + s := by
    rw [neg_sq, mul_pow]; linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg h)]
  have w2 : (-(κ * h * p)) ^ 2 ≤ (κ * h) ^ 2 * r + κ ^ 2 * s := by
    rw [neg_sq, mul_pow]; linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (κ * h)), mul_nonneg (sq_nonneg κ) s0]
  have kk : 1 ≤ κ ^ 2 := one_le_pow₀ k1
  have x5 : h ^ 2 * r + s ≤ 5 := by
    have h2 : h ^ 2 * r + s ≤ κ ^ 2 * (h ^ 2 * r + s) := le_mul_of_one_le_left (by positivity) kk
    nlinarith
  obtain ⟨bA, bB, l, m, l', m', b1, b2, b3, b4, E⟩ := H _ _ w1 x5
  obtain ⟨eA, eB⟩ := E _ _ w2 hx
  have bB' := (H _ _ w2 hx).2.1
  have dw : |-(κ * h * p) - -(h * p)| ≤ M * q := by
    rw [show -(κ * h * p) - -(h * p) = -((κ - 1) * h * p) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity), hq]
    calc (κ - 1) * h * |p| ≤ δ * h * M := by gcongr
      _ = _ := by ring
  have dx : |(κ * h) ^ 2 * r + κ ^ 2 * s - (h ^ 2 * r + s)| ≤ G * q := by
    rw [show (κ * h) ^ 2 * r + κ ^ 2 * s - (h ^ 2 * r + s) = (κ - 1) * (κ + 1) * (h ^ 2 * r + s) by ring,
      abs_of_nonneg (by positivity), hq, hG]
    have t1 : h ^ 2 * r + s ≤ (M ^ 2 + g) * h := by
      have : h ^ 2 * r ≤ h * M ^ 2 := by
        have : h ^ 2 ≤ h := by nlinarith
        exact mul_le_mul this hr r0 h0
      linarith
    calc (κ - 1) * (κ + 1) * (h ^ 2 * r + s) ≤ δ * (5 / 2) * ((M ^ 2 + g) * h) := by gcongr; linarith
      _ = _ := by ring
  have lin : ∀ L L' f x y : ℝ, |L| ≤ C → |L'| ≤ C → |x| ≤ M * q → |y| ≤ G * q →
      |f - (L * x + L' * y)| ≤ C * (x ^ 2 + y ^ 2) → |f| ≤ B * q := fun L L' f x y h1 h2 h3 h4 h5 => by
    have t1 : |L * x| ≤ C * (M * q) := by rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) C0
    have t2 : |L' * y| ≤ C * (G * q) := by rw [abs_mul]; exact mul_le_mul h2 h4 (abs_nonneg _) C0
    have t3 : x ^ 2 ≤ M ^ 2 * q := by
      have := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs, mul_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
    have t4 : y ^ 2 ≤ G ^ 2 * q := by
      have := pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [sq_abs, mul_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
    have t5 := abs_add_le (f - (L * x + L' * y)) (L * x + L' * y)
    rw [sub_add_cancel] at t5
    have t6 := abs_add_le (L * x) (L' * y)
    have t7 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) C0
    rw [hB]; linarith
  have dA := lin _ _ _ _ _ b1 b2 dw dx eA
  have dB := lin _ _ _ _ _ b3 b4 dw dx eB
  have hr' : h * r ≤ M ^ 2 := (mul_le_of_le_one_left r0 h1).trans hr
  rw [← hq]
  simp only [skel]
  generalize At (-(κ * h * p)) ((κ * h) ^ 2 * r + κ ^ 2 * s) = A₁ at *
  generalize At (-(h * p)) (h ^ 2 * r + s) = A₂ at *
  generalize Bt (-(κ * h * p)) ((κ * h) ^ 2 * r + κ ^ 2 * s) = B₁ at *
  generalize Bt (-(h * p)) (h ^ 2 * r + s) = B₂ at *
  rw [show p * A₁ + -(κ * h * r) * B₁ - (p * A₂ + -(h * r) * B₂) =
    p * (A₁ - A₂) + -((κ - 1) * h * r * B₁) + -(h * r * (B₁ - B₂)) by ring]
  refine (abs_add_three _ _ _).trans ?_
  have u1 : |p * (A₁ - A₂)| ≤ M * (B * q) := by rw [abs_mul]; exact mul_le_mul pM dA (abs_nonneg _) hM
  have u2 : |-((κ - 1) * h * r * B₁)| ≤ q * M ^ 2 * C := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (κ - 1) * h * r), hq]
    gcongr
  have u3 : |-(h * r * (B₁ - B₂))| ≤ M ^ 2 * (B * q) := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h * r)]
    exact mul_le_mul hr' dB (abs_nonneg _) (by positivity)
  linarith

end RTS.DstarState
