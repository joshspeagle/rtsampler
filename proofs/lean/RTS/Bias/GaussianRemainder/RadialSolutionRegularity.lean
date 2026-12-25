import RTS.Bias.GaussianRemainder.EndRadius

/-!
# Regularity of a radial solution of `f = g + P f` (paper: `thm:gauss-clean`)

`f` is an even function of the signed radius with `f = g + Z⁻¹ ∫₀^π f(√Φ) sin^{n+1} θ dθ`, where `Φ` is the squared end radius
of a trajectory of the Gaussian flow below the Sturm length. `lip1`: `f` is Lipschitz. `sd`: its second differences are `O(δ²)`.
`sq`: `f` is Lipschitz in the squared radius. All constants grow at most exponentially with the radius.
-/

open Real Set Filter Topology MeasureTheory

namespace RTS.CausticReg
open CausticOde CausticIbp CausticMean

theorem Fm_d {Φ : ℝ → ℝ → ℝ} {A : ℝ → ℝ} (cA : Continuous A) (n : ℕ) {r r' k : ℝ} (cr : Continuous (Φ r)) (cr' : Continuous (Φ r'))
    (h : ∀ θ, |A (Φ r θ) - A (Φ r' θ)| ≤ k) : |Fm Φ A n r - Fm Φ A n r'| ≤ k * π := by
  unfold Fm
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := k)
    (f := fun θ => A (Φ r θ) * sin θ ^ (n + 1) - A (Φ r' θ) * sin θ ^ (n + 1)) fun θ _ => by
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      have a2 : |sin θ ^ (n + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ)
      calc _ ≤ k * 1 := mul_le_mul (h θ) a2 (abs_nonneg _) ((abs_nonneg _).trans (h θ))
        _ = k := mul_one k
  rwa [sub_zero, abs_of_pos pi_pos] at this

theorem Fm_sd {Φ : ℝ → ℝ → ℝ} {A : ℝ → ℝ} (cA : Continuous A) (n : ℕ) {r r₁ r₂ k : ℝ} (cr : Continuous (Φ r)) (c1 : Continuous (Φ r₁))
    (c2 : Continuous (Φ r₂)) (h : ∀ θ, |A (Φ r₁ θ) + A (Φ r₂ θ) - 2 * A (Φ r θ)| ≤ k) :
    |Fm Φ A n r₁ + Fm Φ A n r₂ - 2 * Fm Φ A n r| ≤ k * π := by
  unfold Fm
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := k)
    (f := fun θ => A (Φ r₁ θ) * sin θ ^ (n + 1) + A (Φ r₂ θ) * sin θ ^ (n + 1) - 2 * (A (Φ r θ) * sin θ ^ (n + 1))) fun θ _ => by
      have e : A (Φ r₁ θ) * sin θ ^ (n + 1) + A (Φ r₂ θ) * sin θ ^ (n + 1) - 2 * (A (Φ r θ) * sin θ ^ (n + 1)) =
        (A (Φ r₁ θ) + A (Φ r₂ θ) - 2 * A (Φ r θ)) * sin θ ^ (n + 1) := by ring
      rw [e, Real.norm_eq_abs, abs_mul]
      have a2 : |sin θ ^ (n + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ)
      calc _ ≤ k * 1 := mul_le_mul (h θ) a2 (abs_nonneg _) ((abs_nonneg _).trans (h θ))
        _ = k := mul_one k
  rwa [sub_zero, abs_of_pos pi_pos] at this

theorem K1_nn {n : ℕ} {X b Z B : ℝ} (X0 : 0 ≤ X) (b0 : 0 ≤ b) (Z0 : 0 ≤ Z) (B0 : 0 ≤ B) : 0 ≤ K1 n X b Z B := by
  rw [K1]; have := pi_pos; positivity

theorem K2_nn {n : ℕ} {X b Z B L : ℝ} (X0 : 0 ≤ X) (b0 : 0 ≤ b) (Z0 : 0 ≤ Z) (B0 : 0 ≤ B) (L0 : 0 ≤ L) : 0 ≤ K2 n X b Z B L := by
  rw [K2]; have := pi_pos; positivity

theorem EB_K1 (n : ℕ) {X Z B : ℝ → ℝ} (hX : EB X) (hZ : EB Z) (hB : EB B) : EB fun b => K1 n (X b) b (Z b) (B b) :=
  ((hB.mul hX).mul (((EB.const 2).mul hZ).add ((((EB.const _).mul hZ).add ((EB.id.mul hX).mul (hZ.pow 2))).mul (EB.const π)))).add
    ((hB.mul ((hX.add (EB.id.mul hX)).mul hZ)).mul (EB.const π))

theorem EB_K2 (n : ℕ) {X Z B L : ℝ → ℝ} (hX : EB X) (hZ : EB Z) (hB : EB B) (hL : EB L) : EB fun b => K2 n (X b) b (Z b) (B b) (L b) :=
  (((hB.mul hX).add (((EB.const 2).mul hL).mul (hX.pow 2))).mul
    (((EB.const 2).mul hZ).add ((((EB.const _).mul hZ).add ((EB.id.mul hX).mul (hZ.pow 2))).mul (EB.const π)))).add
    (((hB.mul (((EB.id.mul hX).add ((EB.const 2).mul hX)).mul hZ)).add
      ((EB.const 2).mul ((hL.mul hX).mul (((EB.id.mul hX).add hX).mul hZ)))).mul (EB.const π))

/-- The hypotheses on `f` and on the source `g`. -/
structure Eqn (c S : ℝ) (n : ℕ) (f g U V : ℝ → ℝ) : Prop where
  cont : Continuous f
  even : ∀ r, f (-r) = f r
  eU : EB U
  U0 : ∀ b, 0 ≤ b → 0 ≤ U b
  hU : ∀ b r, |r| ≤ b → |f r| ≤ U b
  eV : EB V
  V0 : ∀ b, 0 ≤ b → 0 ≤ V b
  g1 : ∀ b r r', |r| ≤ b → |r'| ≤ b → |g r - g r'| ≤ V b * |r - r'|
  g2 : ∀ b r δ, |r| ≤ b → |r + δ| ≤ b → |r - δ| ≤ b → |g (r + δ) + g (r - δ) - 2 * g r| ≤ V b * δ ^ 2
  eq : ∀ r, f r = g r + (Zn n)⁻¹ * Fm (Ph c S) (fun ρ => f √ρ) n r

section one
variable {c S : ℝ} {n : ℕ} {f g U V : ℝ → ℝ}

theorem Xb_nn {b : ℝ} (hc : 0 < c) (c1 : c ≤ 1) (hS : S ∈ Ioo 0 (π / √(3 * c))) (b0 : 0 ≤ b) : 0 ≤ Xb c S b := (dat hc c1 hS b0).X0

/-- The radius that separates the two cases. -/
noncomputable def r₀ (c S : ℝ) : ℝ := S / (4 * (Xb c S S + 1))

theorem r0_spec (hc : 0 < c) (c1 : c ≤ 1) (hS : S ∈ Ioo 0 (π / √(3 * c))) :
    0 < r₀ c S ∧ r₀ c S ≤ S / 4 ∧ ∀ r θ, |r| ≤ 2 * r₀ c S → |r| ≤ S ∧ S / 2 ≤ √(Ph c S r θ) ∧ √(Ph c S r θ) ≤ 2 * S := by
  have S0 := hS.1
  have X0 := Xb_nn hc c1 hS S0.le
  have h0 : 0 < r₀ c S := by unfold r₀; positivity
  have e : r₀ c S * (4 * (Xb c S S + 1)) = S := by unfold r₀; field_simp
  have h1 : r₀ c S ≤ S / 4 := by nlinarith [mul_nonneg h0.le X0]
  refine ⟨h0, h1, fun r θ hr => ?_⟩
  have rS : |r| ≤ S := by linarith
  have h := (dat hc c1 hS S0.le).sr r 0 θ rS (by simpa using S0.le)
  rw [sqrt_Ph_zero c S0.le, sub_zero] at h
  have h2 : Xb c S S * |r| ≤ S / 2 := by nlinarith [mul_le_mul_of_nonneg_left hr X0]
  have h3 := abs_le.mp (h.trans h2)
  exact ⟨rS, by linarith [h3.1], by linarith [h3.2]⟩

/-- **The solution is Lipschitz in the radius.** -/
theorem lip1 (hc : 0 < c) (c1 : c ≤ 1) (hS : S ∈ Ioo 0 (π / √(3 * c))) (H : Eqn c S n f g U V) :
    ∃ L : ℝ → ℝ, EB L ∧ (∀ b, 0 ≤ b → 0 ≤ L b) ∧ ∀ b r r', |r| ≤ b → |r'| ≤ b → |f r - f r'| ≤ L b * |r - r'| := by
  have S0 := hS.1
  obtain ⟨h0, h1, hr0⟩ := r0_spec hc c1 hS
  have cA : Continuous fun ρ => f √ρ := H.cont.comp Real.continuous_sqrt
  have Z0 := inv_pos.mpr (Zn_pos n)
  have p0 := pi_pos
  set L₁ : ℝ → ℝ := fun b => V b + (Zn n)⁻¹ * K1 n (Xb c S b) b (Xb c S b / r₀ c S) (U (b + S))
  have L₁0 : ∀ b, 0 ≤ b → 0 ≤ L₁ b := fun b hb => by
    have X0 := Xb_nn hc c1 hS hb
    have := K1_nn (n := n) X0 hb (div_nonneg X0 h0.le) (H.U0 (b + S) (by positivity))
    have := H.V0 b hb
    simp only [L₁]; positivity
  have step1 : ∀ b r r', |r| ≤ b → |r'| ≤ b → r₀ c S ≤ r' → |f r - f r'| ≤ L₁ b * |r - r'| := fun b r r' hr hr' h' => by
    have b0 : 0 ≤ b := (abs_nonneg _).trans hr
    have D := dat hc c1 hS b0
    have hB : ∀ ρ ∈ Icc 0 ((b + S) ^ 2), |f √ρ| ≤ U (b + S) := fun ρ hρ => H.hU _ _ (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hρ.2⟩)
    have k := stage1 D cA hB n h0 hr hr' h'
    have kg := H.g1 b r r' hr hr'
    rw [H.eq r, H.eq r']
    have e : g r + (Zn n)⁻¹ * Fm (Ph c S) (fun ρ => f √ρ) n r - (g r' + (Zn n)⁻¹ * Fm (Ph c S) (fun ρ => f √ρ) n r') =
      (g r - g r') + (Zn n)⁻¹ * (Fm (Ph c S) (fun ρ => f √ρ) n r - Fm (Ph c S) (fun ρ => f √ρ) n r') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos Z0]
    have := mul_le_mul_of_nonneg_left k Z0.le
    simp only [L₁]; linarith
  have X0 := Xb_nn hc c1 hS S0.le
  set k₀ := (Zn n)⁻¹ * (L₁ (2 * S) * Xb c S S * π)
  have k0 : 0 ≤ k₀ := by have := L₁0 (2 * S) (by positivity); positivity
  refine ⟨fun b => L₁ b + k₀, ?_, fun b hb => add_nonneg (L₁0 b hb) k0, fun b r r' hr hr' => ?_⟩
  · have X := EB_Xb c S0.le
    exact (H.eV.add ((EB.const _).mul (EB_K1 n X ((congrArg EB (by funext b; rw [div_eq_mul_inv])).mpr (X.mul (EB.const (r₀ c S)⁻¹)))
      (H.eU.shift S0.le)))).add (EB.const _)
  · have b0 : 0 ≤ b := (abs_nonneg _).trans hr
    have ab : ∀ r, f |r| = f r := fun r => by
      rcases abs_choice r with h | h <;> rw [h]
      exact H.even r
    have dr : abs (|r| - |r'|) ≤ |r - r'| := abs_abs_sub_abs_le_abs_sub r r'
    rw [← ab r, ← ab r']
    have ar : abs (|r|) ≤ b := by rwa [abs_abs]
    have ar' : abs (|r'|) ≤ b := by rwa [abs_abs]
    have sn : abs (|r|) = |r| := abs_abs r
    have sn' : abs (|r'|) = |r'| := abs_abs r'
    generalize |r| = s at dr ar sn ⊢
    generalize |r'| = s' at dr ar' sn' ⊢
    have fin : ∀ {K : ℝ}, 0 ≤ K → K ≤ L₁ b + k₀ → |f s - f s'| ≤ K * |s - s'| → |f s - f s'| ≤ (L₁ b + k₀) * |r - r'| :=
      fun hK hK' h => h.trans (mul_le_mul hK' dr (abs_nonneg _) (hK.trans hK'))
    by_cases h2 : r₀ c S ≤ s'
    · exact fin (L₁0 b b0) (by linarith) (step1 b _ _ ar ar' h2)
    by_cases h3 : r₀ c S ≤ s
    · refine fin (L₁0 b b0) (by linarith) ?_
      rw [abs_sub_comm (f _), abs_sub_comm s]
      exact step1 b _ _ ar' ar h3
    push Not at h2 h3
    -- both radii are small
    have k := Fm_d (Φ := Ph c S) cA n (r := s) (r' := s') (k := L₁ (2 * S) * (Xb c S S * |s - s'|))
      ((dat hc c1 hS S0.le).cΦ _) ((dat hc c1 hS S0.le).cΦ _) fun θ => by
        obtain ⟨s1, s2, s3⟩ := hr0 s θ (by linarith)
        obtain ⟨t1, t2, t3⟩ := hr0 s' θ (by linarith)
        refine (step1 (2 * S) _ _ (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]) (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]) (by linarith)).trans ?_
        exact mul_le_mul_of_nonneg_left ((dat hc c1 hS S0.le).sr _ _ θ s1 t1) (L₁0 _ (by positivity))
    have kg := H.g1 b _ _ ar ar'
    refine fin (K := V b + k₀) (add_nonneg (H.V0 b b0) k0) (by
      have X0 := Xb_nn hc c1 hS b0
      have := mul_nonneg Z0.le (K1_nn (n := n) X0 b0 (div_nonneg X0 h0.le) (H.U0 (b + S) (by positivity)))
      simp only [L₁]; linarith) ?_
    rw [H.eq s, H.eq s']
    have e : g s + (Zn n)⁻¹ * Fm (Ph c S) (fun ρ => f √ρ) n s - (g s' + (Zn n)⁻¹ * Fm (Ph c S) (fun ρ => f √ρ) n s') =
      (g s - g s') + (Zn n)⁻¹ * (Fm (Ph c S) (fun ρ => f √ρ) n s - Fm (Ph c S) (fun ρ => f √ρ) n s') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (Zn n)⁻¹, abs_of_pos Z0]
    have := mul_le_mul_of_nonneg_left k Z0.le
    have e2 : (Zn n)⁻¹ * (L₁ (2 * S) * (Xb c S S * |s - s'|) * π) = k₀ * |s - s'| := by simp only [k₀]; ring
    rw [add_mul]
    linarith

omit c n g U V in
/-- The comparison of three end radii that stay away from the origin. -/
theorem small_pt {f : ℝ → ℝ} {S X M L s s₁ s₂ P P₁ P₂ δ : ℝ} (S0 : 0 < S) (M0 : 0 ≤ M) (L0 : 0 ≤ L) (q1 : s ^ 2 = P)
    (q2 : s₁ ^ 2 = P₁) (q3 : s₂ ^ 2 = P₂) (hs : S / 2 ≤ s) (e1 : |s₁ - s₂| ≤ X * (2 * |δ|)) (e2 : |s₁ - s| ≤ X * |δ|) (e3 : |s₂ - s| ≤ X * |δ|)
    (e4 : |P₁ + P₂ - 2 * P| ≤ X * δ ^ 2) (k1 : |f s₁ + f s₂ - 2 * f ((s₁ + s₂) / 2)| ≤ M * ((s₁ - s₂) / 2) ^ 2)
    (k2 : |f ((s₁ + s₂) / 2) - f s| ≤ L * |(s₁ + s₂) / 2 - s|) :
    |f s₁ + f s₂ - 2 * f s| ≤ (M * X ^ 2 + L * ((X + 2 * X ^ 2) / S)) * δ ^ 2 := by
  have f2 := pow_le_pow_left₀ (abs_nonneg _) e2 2
  have f3 := pow_le_pow_left₀ (abs_nonneg _) e3 2
  rw [sq_abs, mul_pow, sq_abs] at f2 f3
  have s0 : 0 ≤ 2 * s := by linarith
  have sm : |s₁ + s₂ - 2 * s| ≤ (X + 2 * X ^ 2) / S * δ ^ 2 := by
    have id : 2 * s * (s₁ + s₂ - 2 * s) = (P₁ + P₂ - 2 * P) - ((s₁ - s) ^ 2 + (s₂ - s) ^ 2) := by
      rw [← q1, ← q2, ← q3]; ring
    have h3 : 2 * s * |s₁ + s₂ - 2 * s| ≤ (X + 2 * X ^ 2) * δ ^ 2 := by
      have e : 2 * s * |s₁ + s₂ - 2 * s| = |2 * s * (s₁ + s₂ - 2 * s)| := by rw [abs_mul (2 * s), abs_of_nonneg s0]
      rw [e, id]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (add_nonneg (sq_nonneg (s₁ - s)) (sq_nonneg (s₂ - s)))]
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ S0]
    have := mul_le_mul_of_nonneg_right (show S ≤ 2 * s by linarith) (abs_nonneg (s₁ + s₂ - 2 * s))
    linarith
  have k3 : ((s₁ - s₂) / 2) ^ 2 ≤ X ^ 2 * δ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) e1 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at this
    have e : ((s₁ - s₂) / 2) ^ 2 = (s₁ - s₂) ^ 2 / 4 := by ring
    rw [e]; linarith
  have k4 : |(s₁ + s₂) / 2 - s| ≤ (X + 2 * X ^ 2) / S * δ ^ 2 / 2 := by
    rw [show (s₁ + s₂) / 2 - s = (s₁ + s₂ - 2 * s) / 2 by ring, abs_div, abs_two]; linarith
  have e : f s₁ + f s₂ - 2 * f s = (f s₁ + f s₂ - 2 * f ((s₁ + s₂) / 2)) + 2 * (f ((s₁ + s₂) / 2) - f s) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul 2, abs_two]
  have k5 := mul_le_mul_of_nonneg_left k3 M0
  have k6 := mul_le_mul_of_nonneg_left k4 L0
  have k7 : (M * X ^ 2 + L * ((X + 2 * X ^ 2) / S)) * δ ^ 2 = M * (X ^ 2 * δ ^ 2) + 2 * (L * ((X + 2 * X ^ 2) / S * δ ^ 2 / 2)) := by ring
  rw [k7]
  linarith

/-- **The second differences of the solution are `O(δ²)`.** -/
theorem sd (hc : 0 < c) (c1 : c ≤ 1) (hS : S ∈ Ioo 0 (π / √(3 * c))) (H : Eqn c S n f g U V) :
    ∃ M : ℝ → ℝ, EB M ∧ (∀ b, 0 ≤ b → 0 ≤ M b) ∧ (∀ b r δ, |r + δ| ≤ b → |r - δ| ≤ b → |f (r + δ) + f (r - δ) - 2 * f r| ≤ M b * δ ^ 2) := by
  obtain ⟨L, eL, L0, hL⟩ := lip1 hc c1 hS H
  have S0 := hS.1
  obtain ⟨h0, h1, hr0⟩ := r0_spec hc c1 hS
  have cA : Continuous fun ρ => f √ρ := H.cont.comp Real.continuous_sqrt
  have Z0 := inv_pos.mpr (Zn_pos n)
  have p0 := pi_pos
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ → ℝ, M₁ = fun b => V b + (Zn n)⁻¹ * K2 n (Xb c S b) b (Xb c S b / r₀ c S) (U (b + S)) (L (b + S)) := ⟨_, rfl⟩
  have M₁0 : ∀ b, 0 ≤ b → 0 ≤ M₁ b := fun b hb => by
    have X0 := Xb_nn hc c1 hS hb
    have := K2_nn (n := n) X0 hb (div_nonneg X0 h0.le) (H.U0 (b + S) (by positivity)) (L0 (b + S) (by positivity))
    have := H.V0 b hb
    rw [hM₁]; positivity
  have split : ∀ r δ, f (r + δ) + f (r - δ) - 2 * f r = (g (r + δ) + g (r - δ) - 2 * g r) +
      (Zn n)⁻¹ * (Fm (Ph c S) (fun ρ => f √ρ) n (r + δ) + Fm (Ph c S) (fun ρ => f √ρ) n (r - δ) - 2 * Fm (Ph c S) (fun ρ => f √ρ) n r) :=
    fun r δ => by rw [H.eq (r + δ), H.eq (r - δ), H.eq r]; ring
  have rb : ∀ {b r δ : ℝ}, |r + δ| ≤ b → |r - δ| ≤ b → |r| ≤ b := fun {b r δ} h1 h2 => by
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have step1 : ∀ b r δ, |r + δ| ≤ b → |r - δ| ≤ b → r₀ c S ≤ r → |f (r + δ) + f (r - δ) - 2 * f r| ≤ M₁ b * δ ^ 2 := fun b r δ h1 h2 hr => by
    have hb := rb h1 h2
    have b0 : 0 ≤ b := (abs_nonneg _).trans hb
    have D := dat hc c1 hS b0
    have hs : ∀ ρ ∈ Icc 0 ((b + S) ^ 2), |√ρ| ≤ b + S := fun ρ hρ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hρ.2⟩
    have k := stage2 D cA (fun ρ hρ => H.hU _ _ (hs ρ hρ)) (L0 (b + S) (by positivity)) (fun ρ hρ ρ' hρ' => hL _ _ _ (hs ρ hρ) (hs ρ' hρ'))
      n h0 hr hb h1 h2
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos Z0]
    have := mul_le_mul_of_nonneg_left k Z0.le
    have := H.g2 b r δ hb h1 h2
    rw [hM₁]; linarith
  have X0 := Xb_nn hc c1 hS S0.le
  have L2 := L0 (2 * S) (by positivity)
  have M2 := M₁0 (2 * S) (by positivity)
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = M₁ (2 * S) * Xb c S S ^ 2 + L (2 * S) * ((Xb c S S + 2 * Xb c S S ^ 2) / S) := ⟨_, rfl⟩
  have k10 : 0 ≤ k₁ := by rw [hk₁]; positivity
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (Zn n)⁻¹ * (k₁ * π) := ⟨_, rfl⟩
  have k0 : 0 ≤ k₀ := by rw [hk₀]; positivity
  have r2 : 0 < (r₀ c S ^ 2)⁻¹ := by positivity
  refine ⟨fun b => M₁ b + k₀ + 4 * (r₀ c S ^ 2)⁻¹ * U b, ?_, fun b hb => ?_, fun b r δ h1 h2 => ?_⟩
  · have X := EB_Xb c S0.le
    rw [hM₁]
    exact ((H.eV.add ((EB.const _).mul (EB_K2 n X ((congrArg EB (by funext b; rw [div_eq_mul_inv])).mpr (X.mul (EB.const (r₀ c S)⁻¹)))
      (H.eU.shift S0.le) (eL.shift S0.le)))).add (EB.const _)).add ((EB.const _).mul H.eU)
  · have := M₁0 b hb; have := H.U0 b hb; positivity
  · have hb := rb h1 h2
    have b0 : 0 ≤ b := (abs_nonneg _).trans hb
    have U0 := H.U0 b b0
    have m0 := M₁0 b b0
    have d0 := sq_nonneg δ
    have t : 0 ≤ 4 * (r₀ c S ^ 2)⁻¹ * U b := by positivity
    by_cases c2 : r₀ c S ≤ r
    · exact (step1 b r δ h1 h2 c2).trans (mul_le_mul_of_nonneg_right (by linarith) d0)
    by_cases c3 : r₀ c S ≤ -r
    · have k := step1 b (-r) δ (by rw [show -r + δ = -(r - δ) by ring, abs_neg]; exact h2)
        (by rw [show -r - δ = -(r + δ) by ring, abs_neg]; exact h1) c3
      rw [show -r + δ = -(r - δ) by ring, show -r - δ = -(r + δ) by ring, H.even, H.even, H.even, add_comm (f (r - δ))] at k
      exact k.trans (mul_le_mul_of_nonneg_right (by linarith) d0)
    push Not at c2 c3
    have rs : |r| ≤ r₀ c S := abs_le.mpr ⟨by linarith, c2.le⟩
    by_cases c4 : |δ| ≤ r₀ c S
    · -- everything is small
      have a1 : |r + δ| ≤ 2 * r₀ c S := (abs_add_le _ _).trans (by linarith)
      have a2 : |r - δ| ≤ 2 * r₀ c S := (abs_sub _ _).trans (by linarith)
      have D := dat hc c1 hS S0.le
      have k := Fm_sd (Φ := Ph c S) cA n (r := r) (r₁ := r + δ) (r₂ := r - δ) (k := k₁ * δ ^ 2) (D.cΦ _) (D.cΦ _) (D.cΦ _) fun θ => by
        obtain ⟨u1, u2, u3⟩ := hr0 r θ (by linarith)
        obtain ⟨v1, v2, v3⟩ := hr0 (r + δ) θ a1
        obtain ⟨w1, w2, w3⟩ := hr0 (r - δ) θ a2
        have e1 := D.sr (r + δ) (r - δ) θ v1 w1
        have e2 := D.sr (r + δ) r θ v1 u1
        have e3 := D.sr (r - δ) r θ w1 u1
        have e4 := D.p2 r δ θ u1 v1 w1
        rw [show r + δ - (r - δ) = 2 * δ by ring, abs_mul, abs_two] at e1
        rw [show r + δ - r = δ by ring] at e2
        rw [show r - δ - r = -δ by ring, abs_neg] at e3
        have hm : ∀ a b : ℝ, (a + b) / 2 + (a - b) / 2 = a := fun a b => by ring
        have hm' : ∀ a b : ℝ, (a + b) / 2 - (a - b) / 2 = b := fun a b => by ring
        have k1 := step1 (2 * S) ((√(Ph c S (r + δ) θ) + √(Ph c S (r - δ) θ)) / 2) ((√(Ph c S (r + δ) θ) - √(Ph c S (r - δ) θ)) / 2)
          (by rw [hm, abs_of_nonneg (by linarith)]; exact v3) (by rw [hm', abs_of_nonneg (by linarith)]; exact w3) (by linarith)
        rw [hm, hm'] at k1
        have k2 := hL (2 * S) ((√(Ph c S (r + δ) θ) + √(Ph c S (r - δ) θ)) / 2) (√(Ph c S r θ)) (by rw [abs_of_nonneg (by linarith)]; linarith)
          (by rw [abs_of_nonneg (by linarith)]; exact u3)
        rw [hk₁]
        exact small_pt S0 M2 L2 (Real.sq_sqrt (D.rg r θ u1).1) (Real.sq_sqrt (D.rg (r + δ) θ v1).1) (Real.sq_sqrt (D.rg (r - δ) θ w1).1)
          u2 e1 e2 e3 e4 k1 k2
      rw [split]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos Z0]
      have k2 := mul_le_mul_of_nonneg_left k Z0.le
      have kg := H.g2 b r δ hb h1 h2
      have vm : V b ≤ M₁ b := by
        have X0 := Xb_nn hc c1 hS b0
        have := mul_nonneg Z0.le (K2_nn (n := n) X0 b0 (div_nonneg X0 h0.le) (H.U0 (b + S) (by positivity)) (L0 (b + S) (by positivity)))
        rw [hM₁]; linarith
      have e2 : (Zn n)⁻¹ * (k₁ * δ ^ 2 * π) = k₀ * δ ^ 2 := by rw [hk₀]; ring
      rw [e2] at k2
      have := mul_le_mul_of_nonneg_right vm d0
      have := mul_nonneg t d0
      linarith
    · -- `δ` is large
      push Not at c4
      have d1 : r₀ c S ^ 2 ≤ δ ^ 2 := by rw [← sq_abs δ]; exact pow_le_pow_left₀ h0.le c4.le 2
      have d2 : 1 ≤ (r₀ c S ^ 2)⁻¹ * δ ^ 2 := by
        rw [inv_mul_eq_div]; exact (one_le_div (by positivity)).mpr d1
      have u1 := H.hU b _ h1
      have u2 := H.hU b _ h2
      have u3 := H.hU b _ hb
      have u4 : |f (r + δ) + f (r - δ) - 2 * f r| ≤ 4 * U b := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two]
        have := abs_add_le (f (r + δ)) (f (r - δ))
        linarith
      have := mul_le_mul_of_nonneg_left d2 (show 0 ≤ 4 * U b by positivity)
      have := mul_nonneg (add_nonneg m0 k0) d0
      linarith

/-- An even continuous function whose second differences are bounded below by `- M δ²` grows with the radius up to `M r²/2`. -/
theorem even_mono {f : ℝ → ℝ} (cf : Continuous f) (ev : ∀ r, f (-r) = f r) {M b : ℝ} (h : ∀ r δ, |r + δ| ≤ b → |r - δ| ≤ b → -(M * δ ^ 2) ≤ f (r + δ) + f (r - δ) - 2 * f r)
    {r r' : ℝ} (h' : |r'| ≤ r) (hr : r ≤ b) : f r' + M / 2 * r' ^ 2 ≤ f r + M / 2 * r ^ 2 := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans h'
  set F := fun s => f s + M / 2 * s ^ 2
  have cF : Continuous F := by fun_prop
  have eF : ∀ s, F (-s) = F s := fun s => by simp only [F, ev, neg_sq]
  obtain ⟨p, hp, mp⟩ := (isCompact_Icc (a := -r) (b := r)).exists_isMaxOn ⟨0, by linarith, r0⟩ cF.continuousOn
  have key : ∀ p ∈ Icc (0 : ℝ) r, (∀ s ∈ Icc (-r) r, F s ≤ F p) → F p ≤ F r := fun p hp mp => by
    have m1 := mp (2 * p - r) ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have k := h p (r - p) (by rw [show p + (r - p) = r by ring, abs_of_nonneg r0]; exact hr)
      (by rw [show p - (r - p) = 2 * p - r by ring]; exact abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    rw [show p + (r - p) = r by ring, show p - (r - p) = 2 * p - r by ring] at k
    simp only [F] at m1 ⊢
    nlinarith
  have r'm : r' ∈ Icc (-r) r := abs_le.mp h'
  rcases le_total 0 p with p0 | p0
  · exact (mp r'm).trans (key p ⟨p0, hp.2⟩ fun s hs => mp hs)
  · refine (mp r'm).trans ?_
    have := key (-p) ⟨by linarith, by linarith [hp.1]⟩ fun s hs => by rw [eF]; exact mp hs
    rwa [eF] at this

/-- **The solution is Lipschitz in the squared radius.** -/
theorem sq {f : ℝ → ℝ} (cf : Continuous f) (ev : ∀ r, f (-r) = f r) {M b : ℝ}
    (h : ∀ r δ, |r + δ| ≤ b → |r - δ| ≤ b → |f (r + δ) + f (r - δ) - 2 * f r| ≤ M * δ ^ 2) {r r' : ℝ} (hr : |r| ≤ b) (hr' : |r'| ≤ b) :
    |f r - f r'| ≤ M / 2 * |r ^ 2 - r' ^ 2| := by
  have ab : ∀ r, f |r| = f r := fun r => by
    rcases abs_choice r with h | h <;> rw [h]
    exact ev r
  have main : ∀ s s', |s'| ≤ s → s ≤ b → |f s - f s'| ≤ M / 2 * (s ^ 2 - s' ^ 2) := fun s s' h1 h2 => by
    have a1 := even_mono cf ev (M := M) (b := b) (fun r δ h3 h4 => (abs_le.mp (h r δ h3 h4)).1) h1 h2
    have a2 := even_mono (f := fun s => -f s) cf.neg (fun r => by rw [ev]) (M := M) (b := b)
      (fun r δ h3 h4 => by linarith [(abs_le.mp (h r δ h3 h4)).2]) h1 h2
    rw [abs_le]; constructor <;> linarith
  rcases le_total |r'| |r| with k | k
  · have := main |r| r' k hr
    rw [ab, sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [abs_of_nonneg]
    have := pow_le_pow_left₀ (abs_nonneg _) k 2
    rw [sq_abs, sq_abs] at this; linarith
  · have := main |r'| r k hr'
    rw [ab, sq_abs] at this
    rw [abs_sub_comm, abs_sub_comm (r ^ 2)]
    refine this.trans (le_of_eq ?_)
    rw [abs_of_nonneg]
    have := pow_le_pow_left₀ (abs_nonneg _) k 2
    rw [sq_abs, sq_abs] at this; linarith

end one

end RTS.CausticReg
