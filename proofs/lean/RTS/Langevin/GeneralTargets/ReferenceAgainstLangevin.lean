import RTS.Langevin.GeneralTargets.EuclideanBrownianMotion
/-!
# The reference chain and the Langevin equation along one path (paper: `thm:langevin-general`)

The Langevin equation is driven by a continuous path `w`, and the reference chain by the scaled increments `nz h w`. One step of length `h`
changes the difference of the two by `mi`, an explicit linear function of the increments of `w` in this step, and by an error of order `h` times
the size of the difference, `h` times the size of the chain and the mean increment (`lang_step`, `diff_step`). No probability is used here.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelPath
open GelOde GelRef GelBm NearFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ c h a : ℝ}

theorem gb {δ K ε x : ℝ} (K0 : 0 < K) (ε0 : 0 ≤ ε) : gronwallBound δ K ε x ≤ (δ + x * ε) * exp (K * x) := by
  have e1 : exp (K * x) - 1 ≤ K * x * exp (K * x) := by
    have a := add_one_le_exp (-(K * x))
    have b := exp_pos (K * x)
    have c : exp (-(K * x)) * exp (K * x) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right a b.le]
  rw [gronwallBound_of_K_ne_0 K0.ne']
  have : ε / K * (exp (K * x) - 1) ≤ ε / K * (K * x * exp (K * x)) := by gcongr
  have e : ε / K * (K * x * exp (K * x)) = x * ε * exp (K * x) := by field_simp
  linarith

/-- The integral of the increments of the path `w` over the step from `a` to `a + h`. -/
noncomputable def ic (w : ℝ → E) (h a : ℝ) : E := ∫ r in (0 : ℝ)..h, (w (a + r) - w a)

/-- The integral of the size of these increments. -/
noncomputable def ib (w : ℝ → E) (h a : ℝ) : ℝ := ∫ r in (0 : ℝ)..h, ‖w (a + r) - w a‖

theorem ib_nonneg (w : ℝ → E) (h0 : 0 ≤ h) (a : ℝ) : 0 ≤ ib w h a := intervalIntegral.integral_nonneg h0 fun _ _ => norm_nonneg _

/-- The constant of one step of the Langevin equation. -/
noncomputable def lk (M γ c : ℝ) : ℝ := (1 + M + γ) * exp (1 + M + γ) * (1 + γ + (M + γ + γ ^ 2) * c) + (M + γ + γ ^ 2) * c

theorem lk_nonneg (M0 : 0 ≤ M) (g0 : 0 ≤ γ) (c0 : 0 ≤ c) : 0 ≤ lk M γ c := by unfold lk; positivity

/-- The inequality between the constants in `lang_step`. -/
theorem lk_num (M0 : 0 ≤ M) (g0 : 0 ≤ γ) (c0 : 0 ≤ c) (h0 : 0 ≤ h) (h1 : h ≤ 1) {δ V R β : ℝ} (δ0 : 0 ≤ δ) (V0 : 0 ≤ V) (R0 : 0 ≤ R) (β0 : 0 ≤ β) :
    (1 + M + γ) * ((δ + h * ((1 + γ) * V + R + (M + γ + γ ^ 2) * c * β)) * exp (1 + M + γ)) + (M + γ + γ ^ 2) * c * β ≤
      lk M γ c * (δ + h * (V + R) + β) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (M + γ + γ ^ 2) * c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = exp (1 + M + γ) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have e0 : 0 ≤ e := by rw [he]; positivity
  rw [lk, ← hQ, ← he]
  have k : 0 ≤ (1 + γ + Q) * (δ + h * (V + R) + β) - (δ + h * ((1 + γ) * V + R + Q * β)) := by
    have : (1 + γ + Q) * (δ + h * (V + R) + β) - (δ + h * ((1 + γ) * V + R + Q * β)) =
        (γ + Q) * δ + Q * (h * V) + (γ + Q) * (h * R) + (1 + γ) * β + Q * β * (1 - h) := by ring
    rw [this]
    have := sub_nonneg.mpr h1
    positivity
  have k2 := mul_nonneg (by positivity : 0 ≤ (1 + M + γ) * e) k
  have k3 : 0 ≤ Q * (δ + h * (V + R)) := by positivity
  nlinarith

/-- **One step of the Langevin equation**, compared with an arbitrary point `z`. The additive noise enters through the increment of the path and
the integral `ic` of the increments. -/
theorem lang_step [CompleteSpace E] (H : Fld s M) (g0 : 0 ≤ γ) (c0 : 0 ≤ c) {w x v : ℝ → E} (S : Sol s γ c w x v) (cw : Continuous w) (a0 : 0 ≤ a)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (z : E × E) :
    ‖x (a + h) - (x a + h • z.2 + c • ic w h a)‖ ≤ lk M γ c * h * (‖(x a, v a) - z‖ + h * (‖z.2‖ + ‖s z.1‖) + ib w h a) ∧
      ‖v (a + h) - (v a + h • (s z.1 - γ • z.2) + c • (w (a + h) - w a) - (γ * c) • ic w h a)‖ ≤
        lk M γ c * h * (‖(x a, v a) - z‖ + h * (‖z.2‖ + ‖s z.1‖) + ib w h a) := by
  have M0 := H.M0
  obtain ⟨X, Y, dX, dY, e⟩ := S.rep H.C1.continuous
  obtain ⟨b, hb⟩ : ∃ b : ℝ → E, b = fun r => w (a + r) - w a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → E, B = fun r => ∫ t in (0 : ℝ)..r, b t := ⟨_, rfl⟩
  have cb : Continuous b := by rw [hb]; fun_prop
  have dB : ∀ r, HasDerivAt B (b r) r := fun r => by rw [hB]; exact (cb.integral_hasStrictDerivAt 0 r).hasDerivAt
  have B0 : B 0 = 0 := by rw [hB]; simp
  have Bh : B h = ic w h a := by rw [hB, hb]; rfl
  obtain ⟨β, hβ⟩ : ∃ β, β = ib w h a := ⟨_, rfl⟩
  have β0 : 0 ≤ β := hβ ▸ ib_nonneg w h0 a
  have Bβ : ∀ r, 0 ≤ r → r ≤ h → ‖B r‖ ≤ β := fun r r0 rh => by
    rw [hB, hβ]
    refine (intervalIntegral.norm_integral_le_integral_norm r0).trans ?_
    have := intervalIntegral.integral_mono_interval (μ := volume) (f := fun t => ‖b t‖) le_rfl r0 rh (.of_forall fun _ => norm_nonneg _)
      (cb.norm.intervalIntegrable _ _)
    rw [hb] at this ⊢; exact this
  obtain ⟨p, hp⟩ : ∃ p : ℝ → E, p = fun r => X (a + r) - z.1 - c • B r := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ → E, q = fun r => Y (a + r) + c • w a - z.2 + (γ * c) • B r := ⟨_, rfl⟩
  have ex : ∀ r, 0 ≤ r → x (a + r) = z.1 + p r + c • B r := fun r r0 => by
    rw [← (e (a + r) (by linarith)).1, hp]; module
  have ev : ∀ r, 0 ≤ r → v (a + r) = z.2 + q r - (γ * c) • B r + c • b r := fun r r0 => by
    have := (e (a + r) (by linarith)).2
    rw [hq, hb]; simp only [this]; module
  have sh : ∀ r, HasDerivAt (fun r => a + r) 1 r := fun r => (hasDerivAt_id r).const_add a
  have dp : ∀ r, 0 ≤ r → HasDerivAt p (z.2 + q r - (γ * c) • B r) r := fun r r0 => by
    have := (((dX (a + r)).scomp r (sh r)).sub_const z.1).sub ((dB r).const_smul c)
    rw [hp]
    refine this.congr_deriv ?_
    rw [one_smul, ev r r0]; module
  have dq : ∀ r, 0 ≤ r → HasDerivAt q (s (z.1 + p r + c • B r) - γ • (z.2 + q r - (γ * c) • B r)) r := fun r r0 => by
    have := ((((dY (a + r)).scomp r (sh r)).add_const (c • w a)).sub_const z.2).add ((dB r).const_smul (γ * c))
    have e2 := ev r r0
    have e1 := ex r r0
    rw [hq] at e2 ⊢
    refine this.congr_deriv ?_
    rw [one_smul, e2, e1]; module
  have cB : ∀ r, 0 ≤ r → r ≤ h → ‖(γ * c) • B r‖ ≤ γ * c * β ∧ ‖c • B r‖ ≤ c * β := fun r r0 rh => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg c0, abs_of_nonneg (mul_nonneg g0 c0)]
    exact ⟨mul_le_mul_of_nonneg_left (Bβ r r0 rh) (by positivity), mul_le_mul_of_nonneg_left (Bβ r r0 rh) c0⟩
  have b1 : ∀ r, 0 ≤ r → r ≤ h → ‖z.2 + q r - (γ * c) • B r - z.2‖ ≤ ‖(p r, q r)‖ + γ * c * β := fun r r0 rh => by
    have e : z.2 + q r - (γ * c) • B r - z.2 = q r - (γ * c) • B r := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_snd_le (p r, q r)) (cB r r0 rh).1)
  have b2 : ∀ r, 0 ≤ r → r ≤ h → ‖s (z.1 + p r + c • B r) - γ • (z.2 + q r - (γ * c) • B r) - (s z.1 - γ • z.2)‖ ≤
      (M + γ) * ‖(p r, q r)‖ + (M + γ ^ 2) * c * β := fun r r0 rh => by
    have e : s (z.1 + p r + c • B r) - γ • (z.2 + q r - (γ * c) • B r) - (s z.1 - γ • z.2) =
        (s (z.1 + p r + c • B r) - s z.1) - γ • (q r - (γ * c) • B r) := by module
    have l := H.lip (z.1 + p r + c • B r) z.1
    have e3 : z.1 + p r + c • B r - z.1 = p r + c • B r := by abel
    rw [e3] at l
    have l2 := l.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_fst_le (p r, q r)) (cB r r0 rh).2)) M0)
    have l3 : ‖γ • (q r - (γ * c) • B r)‖ ≤ γ * (‖(p r, q r)‖ + γ * c * β) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg g0]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_snd_le (p r, q r)) (cB r r0 rh).1)) g0
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add l2 l3).trans (le_of_eq ?_))
    ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖(x a, v a) - z‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  have cwb : b 0 = 0 := by rw [hb]; simp
  have f0 : (p 0, q 0) = (x a, v a) - z := by
    have e1 := ex 0 le_rfl
    have e2 := ev 0 le_rfl
    rw [B0, smul_zero, add_zero, add_zero] at e1
    rw [B0, cwb, smul_zero, smul_zero, add_zero, sub_zero, add_zero] at e2
    rw [e1, e2]
    refine Prod.ext ?_ ?_ <;> simp
  have V0 := norm_nonneg z.2
  have R0 := norm_nonneg (s z.1)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (1 + γ) * ‖z.2‖ + ‖s z.1‖ + (M + γ + γ ^ 2) * c * β := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have K0 : 0 < 1 + M + γ := by linarith
  have G : ∀ r, 0 ≤ r → r ≤ h → ‖(p r, q r)‖ ≤ (δ + h * ε) * exp (1 + M + γ) := fun r r0 rh => by
    have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => (p r, q r)) (δ := δ) (K := 1 + M + γ) (ε := ε) (a := 0) (b := h)
      (fun r hr => ((dp r hr.1).prodMk (dq r hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => ((dp r hr.1).prodMk (dq r hr.1)).hasDerivWithinAt) (by rw [f0, hδ]) (fun r hr => by
        have n := norm_nonneg (p r, q r)
        have m1 := b1 r hr.1 hr.2.le
        have m2 := b2 r hr.1 hr.2.le
        have m1' := norm_le_insert' (z.2 + q r - (γ * c) • B r) z.2
        have m2' := norm_le_insert' (s (z.1 + p r + c • B r) - γ • (z.2 + q r - (γ * c) • B r)) (s z.1 - γ • z.2)
        have m3 : ‖s z.1 - γ • z.2‖ ≤ ‖s z.1‖ + γ * ‖z.2‖ := (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg g0])
        have cβ : 0 ≤ c * β := by positivity
        rw [hε]
        refine max_le ?_ ?_
        · nlinarith [mul_nonneg M0 n, mul_nonneg g0 n, mul_nonneg M0 cβ, mul_nonneg (sq_nonneg γ) cβ, mul_nonneg g0 V0]
        · nlinarith [mul_nonneg M0 n, mul_nonneg g0 n, mul_nonneg g0 cβ, mul_nonneg g0 V0]) r ⟨r0, rh⟩
    refine g.trans ((gb K0 ε0).trans ?_)
    rw [sub_zero]
    have : exp ((1 + M + γ) * r) ≤ exp (1 + M + γ) := exp_le_exp.mpr (by nlinarith)
    gcongr
  have N := lk_num M0 g0 c0 h0 h1 δ0 V0 R0 β0
  rw [← hε] at N
  have Gn : 0 ≤ (δ + h * ε) * exp (1 + M + γ) := by positivity
  have cβ : 0 ≤ c * β := by positivity
  rw [← hδ, ← hβ]
  constructor
  · have k := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => p r - r • z.2) (f' := fun r => z.2 + q r - (γ * c) • B r - z.2) (a := 0) (b := h)
      (C := lk M γ c * (δ + h * (‖z.2‖ + ‖s z.1‖) + β)) (fun r hr => by
        have := (dp r hr.1).sub ((hasDerivAt_id r).smul_const z.2)
        rw [one_smul] at this; exact this.hasDerivWithinAt) (fun r hr => by
        refine ((b1 r hr.1 hr.2.le).trans ?_).trans N
        have := G r hr.1 hr.2.le
        nlinarith [mul_nonneg M0 Gn, mul_nonneg g0 Gn, mul_nonneg M0 cβ, mul_nonneg (sq_nonneg γ) cβ]) h ⟨h0, le_rfl⟩
    have e1 : x (a + h) - (x a + h • z.2 + c • ic w h a) = p h - h • z.2 - (p 0 - (0 : ℝ) • z.2) := by
      have := ex 0 le_rfl
      rw [B0, smul_zero, add_zero, add_zero] at this
      rw [ex h h0, this, Bh]; module
    rw [e1]
    exact k.trans (le_of_eq (by ring))
  · have k := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => q r - r • (s z.1 - γ • z.2))
      (f' := fun r => s (z.1 + p r + c • B r) - γ • (z.2 + q r - (γ * c) • B r) - (s z.1 - γ • z.2)) (a := 0) (b := h)
      (C := lk M γ c * (δ + h * (‖z.2‖ + ‖s z.1‖) + β)) (fun r hr => by
        have := (dq r hr.1).sub ((hasDerivAt_id r).smul_const (s z.1 - γ • z.2))
        rw [one_smul] at this; exact this.hasDerivWithinAt) (fun r hr => by
        refine ((b2 r hr.1 hr.2.le).trans ?_).trans N
        have := mul_le_mul_of_nonneg_left (G r hr.1 hr.2.le) (by positivity : 0 ≤ M + γ)
        nlinarith [mul_nonneg g0 cβ]) h ⟨h0, le_rfl⟩
    have e1 : v (a + h) - (v a + h • (s z.1 - γ • z.2) + c • (w (a + h) - w a) - (γ * c) • ic w h a) =
        q h - h • (s z.1 - γ • z.2) - (q 0 - (0 : ℝ) • (s z.1 - γ • z.2)) := by
      have e2 := ev 0 le_rfl
      rw [B0, cwb, smul_zero, smul_zero, add_zero, sub_zero, add_zero] at e2
      rw [ev h h0, e2, Bh, hb]; module
    rw [e1]
    exact k.trans (le_of_eq (by ring))

end RTS.GelPath
