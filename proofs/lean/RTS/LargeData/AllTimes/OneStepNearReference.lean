import RTS.LargeData.AllTimes.OneStepUnits
/-!
# One step close to the reference chain (paper: `thm:long-langevin`)

`one_step` is the main result of the first half of the proof: if the friction is at least `LngDefs.thr m M`, then there are numbers `k`, which depend
only on `m`, `M` and `γ`, with the following property. On every space, for every strongly log-concave target with these constants and for every
step length `h ≤ 1`, one step of the ray tracer (with noisy scores, with or without partial refreshes) and one step of the reference chain
with the same normal vectors satisfy, as long as the Lyapunov function `φ` is at most `k.δ`,

  `E φ₁^q ≤ (1 - k.c h) φ^q + C_q h J_q`   for every power `q ≥ 1`.

The parts of the proof: `LngForm` has the function `φ` and the choice of its coefficients, `LngDrift` its drift, `LngPow` and `LngInc` the powers of `φ`,
`LngFluc`, `LngKick`, `LngStp` and `LngUnit` the changes in one step, and `LngNoise` the moments of the normal vectors.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LngStep
open Sampler NearFlow GelScore GelRef GelRay GelPrRay LngDefs LngForm LngDrift LngInc LngKick LngStp LngNoise LngUnit
open ConstFrictionMoments (HI)

/-- The mean of a function that is at most a constant plus a term with mean zero plus a multiple of a bounded moment. -/
theorem int_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y L N : Ω → ℝ} {a b K c : ℝ} (hL : HI μ L 0)
    (hN : Integrable N μ ∧ ∫ ω, N ω ∂μ ≤ c) (K0 : 0 ≤ K) (Y0 : ∀ ω, 0 ≤ Y ω) (hY : ∀ ω, Y ω ≤ a + b * L ω + K * N ω) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal (a + K * c) := by
  have i1 : Integrable (fun ω => a + b * L ω) μ := (integrable_const a).add (hL.1.const_mul b)
  have i2 : Integrable (fun ω => K * N ω) μ := hN.1.const_mul K
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (a + b * L ω + K * N ω) ∂μ := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hY ω)
    _ = ENNReal.ofReal (∫ ω, (a + b * L ω + K * N ω) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (i1.add i2) (.of_forall fun ω => (Y0 ω).trans (hY ω))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add i1 i2, integral_add (integrable_const a) (hL.1.const_mul b), integral_const_mul, integral_const_mul, hL.2]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hN.2 K0)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {U : E → ℝ} {m M γ β ε η h c₁ c₂ : ℝ}
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The part of the change of the Lyapunov function with mean zero. -/
noncomputable def li (β ε η γ h c₁ c₂ : ℝ) (s : E → E) (z : Phase E) (w ω : E × E) : ℝ :=
  lin β ε η h (un z.1 - un w.1) ((z.2 : E) - un w.2) (z.2 : E)
    (mU γ h c₁ c₂ (un (s (mid h z))) (z.2 : E) ((ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2 : E) ω.1 ω.2)
    (mZ γ h c₁ c₂ (un (s (mid h z))) (z.2 : E) ((ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2 : E) ω.1 ω.2)
    (mX γ h c₂ ((ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2 : E) ω.2)

theorem lyap_un (D0 : 0 < dd) (z : Phase E) (w : E × E) :
    lyap β ε η z w = phi β ε η (un z.1 - un w.1) ((z.2 : E) - un w.2) ⟪(z.2 : E), un z.1 - un w.1⟫ := lyap_eq D0 z w

/-- The noise of one step. -/
noncomputable def no (γ h c₁ : ℝ) (s : E → E) (z : Phase E) (w ω : E × E) : ℝ :=
  nN (z.2 : E) (dr (un z.1 - un w.1)) (fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2) ω

variable [FiniteDimensional ℝ E]

/-- **One step for fixed normal vectors.** The hypothesis `hC` is the conclusion of `LngInc.inc_pow`, and `hd` the one of `LngDrift.drift_le`. -/
theorem pt (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    {q : ℕ} {C c₀ C₀ l e : ℝ} (z : Phase E) (w : E × E) (l0 : 0 < l) (C0 : 0 ≤ C)
    (hC : ∀ (h e G : ℝ) (X Z u S T du dZ dX mu mZ mX ru rZ rX : E),
      Inc (phi β ε η X Z ⟪u, X⟫) h e G X Z (dirV γ u S) (difV γ Z u S T) du dZ dX mu mZ mX ru rZ rX → ‖u‖ = 1 → ‖u + du‖ = 1 →
      phi β ε η X Z ⟪u, X⟫ ≤ 1 → 0 ≤ h → h ≤ 1 → h ≤ e → 1 ≤ G →
      drift β ε η γ X Z u S T ≤ -(c₀ * phi β ε η X Z ⟪u, X⟫) + C₀ * e ^ 2 →
      phi β ε η (X + dX) (Z + dZ) ⟪u + du, X + dX⟫ ^ (q + 1) ≤ (1 - c₀ / 2 * h) * phi β ε η X Z ⟪u, X⟫ ^ (q + 1) +
        (q + 1) * phi β ε η X Z ⟪u, X⟫ ^ q * lin β ε η h X Z u mu mZ mX + C * h * ((e ^ 2) ^ (q + 1) * G ^ (8 * (q + 1))))
    (he : e = √(err s M h w)) (φ1 : lyap β ε η z w ≤ 1) (φ0 : 0 ≤ lyap β ε η z w)
    (hl : l * (‖un z.1 - un w.1‖ ^ 2 + ‖(z.2 : E) - un w.2‖ ^ 2) ≤ lyap β ε η z w) (n1 : ‖un z.1 - un w.1‖ ^ 2 + ‖(z.2 : E) - un w.2‖ ^ 2 ≤ 1)
    (hd : drift β ε η γ (un z.1 - un w.1) ((z.2 : E) - un w.2) (z.2 : E) (un (s (mid h z))) (un (s w.1)) ≤ -(c₀ * lyap β ε η z w) + C₀ * e ^ 2) (ω : E × E) :
    lyap β ε η (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω) (refP s γ h c₁ c₂ w ω) ^ (q + 1) ≤
      (1 - c₀ / 2 * h) * lyap β ε η z w ^ (q + 1) + (q + 1) * lyap β ε η z w ^ q * li β ε η γ h c₁ c₂ s z w ω +
        C * h * (err s M h w ^ (q + 1) * ((10 ^ 8 * (1 + 1 / l) * lam M γ ^ 10) ^ (8 * (q + 1)) * siz s w ^ (40 * (q + 1)))) *
          no γ h c₁ s z w ω ^ (40 * (q + 1)) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have D0 : (0 : ℝ) < dd := by linarith
  have M0 := H.M0
  obtain ⟨l1, l2, l3, l4⟩ := lam_facts M0 g0
  obtain ⟨e0, e2, e3, e4, e5, e6⟩ := err_facts (s := s) (h := h) D0 M0 w he
  have x1 : ‖un z.1 - un w.1‖ ≤ 1 := by nlinarith [sq_nonneg ‖(z.2 : E) - un w.2‖, norm_nonneg (un z.1 - un w.1)]
  have st := stp_of (c₂ := c₂) H hD g0 h0 h1 hc hs z w ω x1 (dr (un z.1 - un w.1))
  have hh : h ≤ e := le_of_sq_le_sq (by have : 0 ≤ 1 / dd := by positivity
                                        linarith) e0
  have hT : ‖un (s w.1)‖ ≤ bB s M γ (z.2 : E) (dr (un z.1 - un w.1)) (fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2) w ω := by
    refine le_trans ?_ ((le_mul_of_one_le_left (by linarith [siz_one s w]) (one_le_pow₀ l1)).trans (bB_ge (s := s) M0 g0 _ _ _ w ω).2.1)
    have p2 := un_sq D0 w.2
    have t2 := un_sq D0 (s w.1)
    rw [siz, ← p2, ← t2]
    nlinarith [sq_nonneg (‖un (s w.1)‖ - 1), sq_nonneg ‖un w.2‖]
  rw [lyap_un D0 z w] at φ1 φ0 hl hd ⊢
  rw [lyap_un D0]
  obtain ⟨ru, rZ, rX, I⟩ := inc_of st (dr_eq _) l0 φ0 hl n1 e0 e3 e4 hT (score_lip D0 h0.le H l2 z w)
  have B1 := st.B1
  have K1 : 1 ≤ 1 + 1 / l := by have : 0 ≤ 1 / l := by positivity
                                linarith
  have key := hC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I (norm_dir z.2) (by rw [add_sub_cancel]; exact norm_dir _) φ1 h0.le h1 hh
    (by have := one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ (n := 5) B1)
        linarith) hd
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at key
  refine key.trans (le_of_eq ?_)
  rw [e2, li, no, bB]
  congr 1
  rw [show 40 * (q + 1) = 5 * (8 * (q + 1)) by ring, pow_mul (siz s w), pow_mul (nN _ _ _ _), mul_assoc (C * h), mul_assoc (err s M h w ^ (q + 1))]
  congr 2
  rw [← mul_pow, ← mul_pow]
  congr 1; ring

end

/-- **One step close to the reference chain.** Let the target be strongly log-concave with the constants `0 < m ≤ M`, and let the friction be at least
`thr m M = 3 √M max{(M/m - 1)^{1/3}, M/m - 1}`. There are numbers `k` that depend only on `m`, `M` and `γ` and satisfy the relations `k.Ok`, such
that one step of the ray tracer and one step of the reference chain with common normal vectors satisfy `k.Step`: in every dimension `D ≥ 2`, for
every step length `h ≤ 1` and every splitting `c₁² + c₂² = 1` of the friction between the noise of the score and the partial refresh, if the
Lyapunov function is at most `k.δ` before the step, then its `q`-th power decreases in the mean by the factor `1 - k.c h`, up to `C_q h J_q`, for every
`q ≥ 1`. The rate `k.c` and the level `k.δ` do not depend on `q`, on the dimension or on the step length. -/
theorem one_step.{u} {m M γ : ℝ} (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thr m M ≤ γ) :
    ∃ k : LngDefs.Num, k.Ok m M γ ∧ LngDefs.Num.Step.{u} k m M γ := by
  have M0 : 0 < M := by linarith
  obtain ⟨ε, η, C⟩ := exists_coef m0 mM g0 hγ
  obtain ⟨c₀, C₀, δ, c0, C00, δ0, δ1, hd⟩ := drift_le.{u} C m0 mM g0
  obtain ⟨β, hβ⟩ : ∃ β, β = (M + m) / 2 + ε * γ := ⟨_, rfl⟩
  simp only [← hβ] at hd
  have ε0 := C.ε0
  have η0 := C.η0
  have β0 : 0 < β := by rw [hβ]; positivity
  have e2 : ε ^ 2 ≤ β / 2 := by rw [hβ]; nlinarith [mul_le_mul_of_nonneg_left C.ε1 ε0.le]
  choose A A0 hA using fun q : ℕ => inc_pow.{u} (γ := γ) q β0 e2 ε0.le η0.le c0 C00
  obtain ⟨l, hl⟩ : ∃ l, l = min β 1 / 8 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact div_pos (lt_min β0 one_pos) (by norm_num)
  have L1 := (lam_facts M0.le g0.le).1
  refine ⟨⟨β, ε, η, min (c₀ / 2) 1, δ, fun q => A (q - 1) * (10 ^ 8 * (1 + 1 / l) * lam M γ ^ 10) ^ (8 * q) * cN (40 * q), fun q => 40 * q⟩,
    ⟨hβ, ε0, by dsimp only; linarith [C.ε1], η0, ?_, lt_min (by positivity) one_pos, min_le_right _ _, δ0, fun q => ?_⟩, ?_⟩
  · dsimp only
    have t := C.t1
    have k0 : 0 ≤ ε * m := by positivity
    have k1 : 9 / 10 * γ * (ε * m) ≤ (γ - ε) * (ε * m) := mul_le_mul_of_nonneg_right (by linarith [C.ε1]) k0
    have k2 : 0 ≤ γ * (ε * m) := by positivity
    linarith
  · dsimp only
    have a1 := cN_nonneg (40 * q)
    have a2 := A0 (q - 1)
    have a3 : 0 ≤ lam M γ := by linarith
    positivity
  · intro E _ _ _ _ _ U s T hD h c₁ c₂ h0 h1 hc hs z w hφ q hq
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    dsimp only at hφ ⊢
    rw [Nat.add_sub_cancel]
    have H := T.toTar.fld
    have D0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
    obtain ⟨e, he⟩ : ∃ e, e = √(err s M h w) := ⟨_, rfl⟩
    obtain ⟨e0, ee, e3, e4, e5, e6⟩ := err_facts (s := s) (h := h) D0 M0.le w he
    have hh : h ≤ e := le_of_sq_le_sq (by have : 0 ≤ 1 / (Module.finrank ℝ E : ℝ) := by positivity
                                          linarith) e0
    have pos : ∀ (z : Phase E) (w : E × E), 0 ≤ lyap β ε η z w := fun z w => by rw [lyap_un D0]; exact phi_nonneg β0 e2 η0.le _ _ _
    obtain ⟨n1, dn⟩ := hd E (un z.1 - un w.1) ((z.2 : E) - un w.2) (z.2 : E) (un (s (mid h z))) (un (s w.1)) h e (norm_dir z.2) h0.le hh
      (by rw [sub_sub_cancel]; exact e4) (by rw [sub_sub_cancel]; exact e5) e6 (score_conv D0 h0.le H T.conv z w)
      (by rw [← lyap_un D0]; exact hφ)
    rw [← lyap_un D0] at dn
    have hlo : l * (‖un z.1 - un w.1‖ ^ 2 + ‖(z.2 : E) - un w.2‖ ^ 2) ≤ lyap β ε η z w := by
      rw [lyap_un D0, hl]
      have a := phi_ge β0 e2 η0.le (un z.1 - un w.1) ((z.2 : E) - un w.2) ⟪(z.2 : E), un z.1 - un w.1⟫
      have b := mul_nonneg (by positivity : 0 ≤ η / 2) (sq_nonneg ⟪(z.2 : E), un z.1 - un w.1⟫)
      linarith
    have hu₁ : Measurable fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2 :=
      ((GelRun.ray_meas T.cont h _).comp (measurable_const.prodMk measurable_id)).snd
    have P := pt H hD g0.le h0 h1 hc hs z w l0 (A0 q) (fun h e G X Z u S T du dZ dX mu mZ mX ru rZ rX => hA q E h e G X Z u S T du dZ dX mu mZ mX ru rZ rX)
      he (hφ.trans δ1) (pos z w) hlo n1 dn
    have er := err_nonneg s M h w
    have sz := siz_one s w
    have Aq := A0 q
    have I := int_step (μ := (stdGaussian E).prod (stdGaussian E)) (lin_hi hD g0.le h0.le h1 hs hu₁ β ε η (un z.1 - un w.1) ((z.2 : E) - un w.2)
      (un (s (mid h z))) z.2) (nN_mom hD (norm_dir z.2).le (dr_le (un z.1 - un w.1)) hu₁ (40 * (q + 1)))
      (by have a3 : 0 ≤ lam M γ := by linarith
          positivity) (fun ω => pow_nonneg (pos _ _) _) P
    refine I.trans (ENNReal.ofReal_le_ofReal ?_)
    have f0 : 0 ≤ lyap β ε η z w ^ (q + 1) := pow_nonneg (pos z w) _
    have f1 : min (c₀ / 2) 1 * h * lyap β ε η z w ^ (q + 1) ≤ c₀ / 2 * h * lyap β ε η z w ^ (q + 1) := by gcongr; exact min_le_left _ _
    rw [J]
    linarith

end RTS.LngStep
