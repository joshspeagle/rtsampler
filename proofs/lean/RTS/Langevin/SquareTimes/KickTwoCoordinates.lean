import RTS.Langevin.SquareTimes.StateNoiseFrame
import RTS.Langevin.SquareTimes.KickStrictDerivative

/-!
# The kick as a function of two coordinates of the noise (paper: `thm:observable-times`(i), minorization)

For a state with bounded observables let the noise vary along the vectors `n` and `f` of the frame, with bounded values of its other scalars.
Then the velocity pair `(√D x·u/√D, √D u·e)` after the kick is an affine function of these two coordinates, up to a map with a Lipschitz
constant that vanishes as `D → ∞`, and its value at zero is bounded (`kick_close`).
-/

open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsClose

open Sampler LyapunovStep NoisyStep StepNoise StepMoments LimitLinear RadiusKick RadiusOsc CoordStep CoordStable ObsState ObsNoise ObsFrame ObsStrict

/-! ### Strict differentiability on a box -/

theorem bc {m : ℕ} {a M : ℝ} {v : Fin m → ℝ} (h : |a| ≤ M) (hv : ∀ i, |v i| ≤ M) : ∀ i, |Matrix.vecCons a v i| ≤ M :=
  fun i => Fin.cases h hv i

theorem b0 {M : ℝ} : ∀ i, |(![] : Fin 0 → ℝ) i| ≤ M := fun i => i.elim0

section box

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {L : V →L[ℝ] ℝ} {p₀ : V}

/-- The values near the base point. -/
theorem close0 (H : HasStrictFDerivAt f L p₀) {m : ℕ} {g : (Fin m → ℝ) → V} (hg : Continuous g) (M : ℝ) :
    ∃ K D₀ : ℝ, 1 ≤ D₀ ∧ ∀ d : ℝ, D₀ ≤ d → ∀ (p : V) (x : Fin m → ℝ), (∀ i, |x i| ≤ M) → p - p₀ = d⁻¹ • g x →
      |d * f p - d * f p₀| ≤ K := by
  obtain ⟨A, A0, hA⟩ := bdd hg M
  obtain ⟨D₁, D10, h1⟩ := scaled H A one_pos
  refine ⟨(1 + ‖L‖) * A, max 1 D₁, le_max_left _ _, fun d hd p x hx hp => ?_⟩
  have d0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hd)
  have np : ‖p - p₀‖ ≤ A / d := by
    rw [hp, norm_smul, norm_inv, Real.norm_of_nonneg d0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hA x hx) d0.le
  have dp : d * ‖p - p₀‖ ≤ A := by
    calc _ ≤ d * (A / d) := mul_le_mul_of_nonneg_left np d0.le
      _ = A := by field_simp
  have := h1 d ((le_max_right _ _).trans hd) p p₀ np (by rw [sub_self, norm_zero]; positivity)
  have l : |d * L (p - p₀)| ≤ ‖L‖ * A := by
    rw [abs_mul, abs_of_pos d0]
    calc d * |L (p - p₀)| ≤ d * (‖L‖ * ‖p - p₀‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) d0.le
      _ = ‖L‖ * (d * ‖p - p₀‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dp (norm_nonneg _)
  rw [← mul_sub]
  have t := abs_add_le (d * (f p - f p₀) - d * L (p - p₀)) (d * L (p - p₀))
  rw [sub_add_cancel] at t
  linarith

/-- **Differences near the base point.** -/
theorem close_box (H : HasStrictFDerivAt f L p₀) {m n : ℕ} {g : (Fin m → ℝ) → V} (hg : Continuous g) {G₁ G₂ : (Fin n → ℝ) → V}
    {H₁ H₂ : (Fin n → ℝ) → ℝ} (g1 : Continuous G₁) (g2 : Continuous G₂) (k1 : Continuous H₁) (k2 : Continuous H₂) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ d : ℝ, D₀ ≤ d → ∀ (p p' : V) (x x' : Fin m → ℝ) (y : Fin n → ℝ) (δ₁ δ₂ l Δ : ℝ),
      (∀ i, |x i| ≤ M) → (∀ i, |x' i| ≤ M) → (∀ i, |y i| ≤ M) → p - p₀ = d⁻¹ • g x → p' - p₀ = d⁻¹ • g x' →
      d • (p - p') = δ₁ • G₁ y + δ₂ • G₂ y → L (d • (p - p')) = l + d⁻¹ * (δ₁ * H₁ y + δ₂ * H₂ y) → |δ₁| ≤ Δ → |δ₂| ≤ Δ →
      |d * f p - d * f p' - l| ≤ ε * Δ := by
  obtain ⟨A, A0, hA⟩ := bdd hg M
  obtain ⟨B1, B10, b1⟩ := bdd g1 M
  obtain ⟨B2, B20, b2⟩ := bdd g2 M
  obtain ⟨B3, B30, b3⟩ := bdd k1 M
  obtain ⟨B4, B40, b4⟩ := bdd k2 M
  obtain ⟨D₁, D10, h1⟩ := scaled H A (ε := ε / (2 * (B1 + B2))) (by positivity)
  refine ⟨max 1 (max D₁ (2 * (B3 + B4) / ε)), le_max_left _ _, ?_⟩
  intro d hd p p' x x' y δ₁ δ₂ l Δ hx hx' hy hp hp' e1 e2 hδ₁ hδ₂
  have d0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hd)
  have d1 : D₁ ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have d2 : 2 * (B3 + B4) / ε ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have Δ0 : 0 ≤ Δ := (abs_nonneg _).trans hδ₁
  have np : ∀ (q : V) (x : Fin m → ℝ), (∀ i, |x i| ≤ M) → q - p₀ = d⁻¹ • g x → ‖q - p₀‖ ≤ A / d := fun q x hx hq => by
    rw [hq, norm_smul, norm_inv, Real.norm_of_nonneg d0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hA x hx) d0.le
  have a1 := h1 d d1 p p' (np p x hx hp) (np p' x' hx' hp')
  have a2 : d * ‖p - p'‖ ≤ (B1 + B2) * Δ := by
    have : d * ‖p - p'‖ = ‖d • (p - p')‖ := by rw [norm_smul, Real.norm_of_nonneg d0.le]
    rw [this, e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul hδ₁ (b1 y hy) (norm_nonneg _) Δ0
    have := mul_le_mul hδ₂ (b2 y hy) (norm_nonneg _) Δ0
    linarith
  have a3 : |d * L (p - p') - l| ≤ ε / 2 * Δ := by
    rw [← smul_eq_mul, ← map_smul, e2, add_sub_cancel_left, abs_mul, abs_inv, abs_of_pos d0]
    have t : |δ₁ * H₁ y + δ₂ * H₂ y| ≤ (B3 + B4) * Δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul hδ₁ (b3 y hy) (norm_nonneg _) Δ0
      have := mul_le_mul hδ₂ (b4 y hy) (norm_nonneg _) Δ0
      simp only [Real.norm_eq_abs] at *
      linarith
    rw [inv_mul_eq_div, div_le_iff₀ d0]
    refine t.trans ?_
    have := (div_le_iff₀ hε).mp d2
    nlinarith
  have a4 : ε / (2 * (B1 + B2)) * (d * ‖p - p'‖) ≤ ε / 2 * Δ := by
    calc _ ≤ ε / (2 * (B1 + B2)) * ((B1 + B2) * Δ) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by field_simp
  have t := abs_add_le (d * (f p - f p') - d * L (p - p')) (d * L (p - p') - l)
  rw [show d * (f p - f p') - d * L (p - p') + (d * L (p - p') - l) = d * f p - d * f p' - l by ring] at t
  linarith

end box

/-! ### The scalars of the kick -/

/-- The arguments of `eS`. -/
noncomputable def pR (R c₁ c₂ d r P a α β Y k : ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (R + r / d, P / d, a / d, z.1 / c₁ / d, (d ^ 2 + d * Y - α ^ 2 - β ^ 2 - a ^ 2 + (z.2 / c₂) ^ 2) / d ^ 2, 1 + k / d)

/-- The arguments of `SS`. -/
noncomputable def pE (h σ R c₁ c₂ d r P A B a α β Y k w ν δ : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ × ℝ) × ℝ × ℝ :=
  (((1 + k / d) * h, R + r / d + h * (P / d) + h ^ 2 / 4 - 2 * (σ / d) * ((P / d + h / 2) * a + w * (z.1 / c₁)) +
      (σ / d) ^ 2 * (d ^ 2 + d * Y - α ^ 2 - β ^ 2 + (z.1 / c₁) ^ 2 + (z.2 / c₂) ^ 2), -(P / d + h / 2) + σ / d * a), B / d,
    -(A / d + h / 2 * (B / d)) + σ / d * (B / d * a + ν / d * (z.1 / c₁) + (1 + δ / d) * (z.2 / c₂)))

variable {h σ R : ℝ}

/-- `(pR - p₀) d` as a function of `(1/d, r, P, a, α, β, Y, k, z₁, z₂)`. -/
noncomputable def gR (c₁ c₂ : ℝ) (x : Fin 10 → ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (x 1, x 2, x 3, x 8 / c₁, x 6 - x 0 * (x 4 ^ 2 + x 5 ^ 2 + x 3 ^ 2) + x 0 * (x 9 / c₂) ^ 2, x 7)

theorem gR_cont (c₁ c₂ : ℝ) : Continuous (gR c₁ c₂) := by unfold gR; fun_prop

theorem pR_eq {c₁ c₂ d : ℝ} (hd : d ≠ 0) (r P a α β Y k : ℝ) (z : ℝ × ℝ) : pR R c₁ c₂ d r P a α β Y k z - (R, 0, 0, 0, 1, 1) =
    d⁻¹ • gR c₁ c₂ ![d⁻¹, r, P, a, α, β, Y, k, z.1, z.2] := by
  change _ = d⁻¹ • ((r, P, a, z.1 / c₁, Y - d⁻¹ * (α ^ 2 + β ^ 2 + a ^ 2) + d⁻¹ * (z.2 / c₂) ^ 2, k) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
  simp only [pR, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The radial velocity after the kick.** -/
theorem radial_close (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) (c₁ c₂ M : ℝ) :
    ∃ K : ℝ, ∀ ρ ε : ℝ, 0 < ε → ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ d : ℝ, D₀ ≤ d → ∀ r P a α β Y k : ℝ, |r| ≤ M → |P| ≤ M → |a| ≤ M → |α| ≤ M → |β| ≤ M →
      |Y| ≤ M → |k| ≤ M → (∀ z : ℝ × ℝ, ‖z‖ ≤ ρ → 0 < (pR R c₁ c₂ d r P a α β Y k z).2.2.2.2.1) ∧
      |d * (eS h σ (pR R c₁ c₂ d r P a α β Y k 0) + h / 2)| ≤ K ∧
      ∀ z z' : ℝ × ℝ, ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → |d * (eS h σ (pR R c₁ c₂ d r P a α β Y k z) + h / 2) -
        d * (eS h σ (pR R c₁ c₂ d r P a α β Y k z') + h / 2) - cb h σ R / c₁ * (z.1 - z'.1)| ≤ ε * ‖z - z'‖ := by
  obtain ⟨L, H, eL⟩ := eS_strict h0 hσ hR he
  have base := eS_base h0 hσ hR he
  obtain ⟨K, D₁, D11, h1⟩ := close0 H (gR_cont c₁ c₂) (max 1 M)
  refine ⟨K, fun ρ ε hε => ?_⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = max 1 (max M ρ) := ⟨_, rfl⟩
  have m1 : 1 ≤ M' := by rw [hM']; exact le_max_left _ _
  have m2 : M ≤ M' := by rw [hM']; exact (le_max_left _ _).trans (le_max_right _ _)
  have m3 : ρ ≤ M' := by rw [hM']; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A, A0, hA⟩ := bdd (gR_cont c₁ c₂) M'
  obtain ⟨D₂, D21, h2⟩ := close_box H (gR_cont c₁ c₂) (G₁ := fun _ : Fin 3 → ℝ => (0, 0, 0, 1 / c₁, 0, 0))
    (G₂ := fun y => (0, 0, 0, 0, y 0 * (y 1 + y 2) / c₂ ^ 2, 0)) (H₁ := fun _ => 0) (H₂ := fun y => ct h σ R * (y 1 + y 2) / c₂ ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) M' hε
  refine ⟨max D₁ (max D₂ (A + 1)), D11.trans (le_max_left _ _), ?_⟩
  intro d hd r P a α β Y k b1 b2 b3 b4 b5 b6 b7
  have d1 : 1 ≤ d := (D11.trans (le_max_left _ _)).trans hd
  have d0 : 0 < d := by linarith
  have t1 : |d⁻¹| ≤ 1 := by rw [abs_inv, abs_of_pos d0]; exact inv_le_one_of_one_le₀ d1
  have mem : ∀ z : ℝ × ℝ, ‖z‖ ≤ ρ → ∀ i, |(![d⁻¹, r, P, a, α, β, Y, k, z.1, z.2] : Fin 10 → ℝ) i| ≤ M' := fun z hz => by
    rw [Prod.norm_def, max_le_iff] at hz
    exact bc (t1.trans m1) (bc (b1.trans m2) (bc (b2.trans m2) (bc (b3.trans m2) (bc (b4.trans m2) (bc (b5.trans m2) (bc (b6.trans m2)
      (bc (b7.trans m2) (bc (hz.1.trans m3) (bc (hz.2.trans m3) b0)))))))))
  refine ⟨fun z hz => ?_, ?_, fun z z' hz hz' => ?_⟩
  · have e := pR_eq (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P a α β Y k z
    have n : ‖pR R c₁ c₂ d r P a α β Y k z - (R, 0, 0, 0, 1, 1)‖ < 1 := by
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg d0.le, inv_mul_lt_iff₀ d0]
      have : A + 1 ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
      linarith [hA _ (mem z hz)]
    have c : ‖(pR R c₁ c₂ d r P a α β Y k z - (R, 0, 0, 0, 1, 1)).2.2.2.2.1‖ < 1 :=
      lt_of_le_of_lt ((norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))))) n
    change ‖(pR R c₁ c₂ d r P a α β Y k z).2.2.2.2.1 - 1‖ < 1 at c
    rw [Real.norm_eq_abs] at c
    linarith [(abs_lt.mp c).1]
  · have := h1 d ((le_max_left _ _).trans hd) _ _ (bc (t1.trans (le_max_left _ _)) (bc (b1.trans (le_max_right _ _))
      (bc (b2.trans (le_max_right _ _)) (bc (b3.trans (le_max_right _ _)) (bc (b4.trans (le_max_right _ _))
      (bc (b5.trans (le_max_right _ _)) (bc (b6.trans (le_max_right _ _)) (bc (b7.trans (le_max_right _ _))
      (bc (a := (0 : ℝ × ℝ).1) (by simp) (bc (a := (0 : ℝ × ℝ).2) (by simp) b0))))))))))
      (pR_eq (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P a α β Y k 0)
    rw [base] at this
    rw [show d * (eS h σ (pR R c₁ c₂ d r P a α β Y k 0) + h / 2) = d * eS h σ (pR R c₁ c₂ d r P a α β Y k 0) - d * -(h / 2) by ring]
    exact this
  · have hz1 := hz
    have hz2 := hz'
    rw [Prod.norm_def, max_le_iff] at hz1 hz2
    have nd := le_refl ‖z - z'‖
    rw [Prod.norm_def (z - z'), max_le_iff] at nd
    have ed : d • (pR R c₁ c₂ d r P a α β Y k z - pR R c₁ c₂ d r P a α β Y k z') =
        (0, 0, 0, (z.1 - z'.1) / c₁, d⁻¹ * ((z.2 - z'.2) * (z.2 + z'.2) / c₂ ^ 2), 0) := by
      simp only [pR, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
    have := h2 d (((le_max_left _ _).trans (le_max_right _ _)).trans hd) _ _ _ _ ![d⁻¹, z.2, z'.2] (z.1 - z'.1) (z.2 - z'.2)
      (cb h σ R / c₁ * (z.1 - z'.1)) ‖z - z'‖ (mem z hz) (mem z' hz') (bc (t1.trans m1) (bc (hz1.2.trans m3) (bc (hz2.2.trans m3) b0)))
      (pR_eq (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P a α β Y k z) (pR_eq (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P a α β Y k z')
      (by
        rw [ed]
        change _ = (z.1 - z'.1) • ((0, 0, 0, 1 / c₁, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) +
          (z.2 - z'.2) • ((0, 0, 0, 0, d⁻¹ * (z.2 + z'.2) / c₂ ^ 2, 0) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)
      (by
        rw [ed, eL]
        change _ = _ + d⁻¹ * ((z.1 - z'.1) * 0 + (z.2 - z'.2) * (ct h σ R * (z.2 + z'.2) / c₂ ^ 2))
        ring) nd.1 nd.2
    refine le_of_eq_of_le ?_ this
    congr 1; ring

/-- `(pE - p₀) d` as a function of `(1/d, r, P, A, B, a, α, β, Y, k, w, ν, δ, z₁, z₂)`. -/
noncomputable def gE (h σ c₁ c₂ : ℝ) (x : Fin 15 → ℝ) : (ℝ × ℝ × ℝ) × ℝ × ℝ :=
  ((x 9 * h, x 1 + h * x 2 - 2 * σ * ((x 0 * x 2 + h / 2) * x 5 + x 10 * (x 13 / c₁)) +
      σ ^ 2 * (x 8 + x 0 * (-x 6 ^ 2 - x 7 ^ 2 + (x 13 / c₁) ^ 2 + (x 14 / c₂) ^ 2)), -x 2 + σ * x 5), x 4,
    -(x 3 + h / 2 * x 4) + σ * (x 0 * x 4 * x 5 + x 0 * x 11 * (x 13 / c₁) + (1 + x 0 * x 12) * (x 14 / c₂)))

theorem gE_cont (h σ c₁ c₂ : ℝ) : Continuous (gE h σ c₁ c₂) := by unfold gE; fun_prop

theorem pE_eq {c₁ c₂ d : ℝ} (hd : d ≠ 0) (r P A B a α β Y k w ν δ : ℝ) (z : ℝ × ℝ) :
    pE h σ R c₁ c₂ d r P A B a α β Y k w ν δ z - ((h, R + h ^ 2 / 4 + σ ^ 2, -(h / 2)), 0, 0) =
    d⁻¹ • gE h σ c₁ c₂ ![d⁻¹, r, P, A, B, a, α, β, Y, k, w, ν, δ, z.1, z.2] := by
  change _ = d⁻¹ • (((k * h, r + h * P - 2 * σ * ((d⁻¹ * P + h / 2) * a + w * (z.1 / c₁)) +
      σ ^ 2 * (Y + d⁻¹ * (-α ^ 2 - β ^ 2 + (z.1 / c₁) ^ 2 + (z.2 / c₂) ^ 2)), -P + σ * a), B,
    -(A + h / 2 * B) + σ * (d⁻¹ * B * a + d⁻¹ * ν * (z.1 / c₁) + (1 + d⁻¹ * δ) * (z.2 / c₂))) : (ℝ × ℝ × ℝ) × ℝ × ℝ)
  simp only [pE, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

theorem pE_diff {c₁ c₂ d : ℝ} (hd : d ≠ 0) (r P A B a α β Y k w ν δ : ℝ) (z z' : ℝ × ℝ) :
    d • (pE h σ R c₁ c₂ d r P A B a α β Y k w ν δ z - pE h σ R c₁ c₂ d r P A B a α β Y k w ν δ z') =
      ((0, (z.1 - z'.1) * (-2 * σ * w / c₁ + σ ^ 2 * d⁻¹ * (z.1 + z'.1) / c₁ ^ 2) + (z.2 - z'.2) * (σ ^ 2 * d⁻¹ * (z.2 + z'.2) / c₂ ^ 2),
        0), 0, (z.1 - z'.1) * (σ * d⁻¹ * ν / c₁) + (z.2 - z'.2) * (σ * (1 + d⁻¹ * δ) / c₂)) := by
  simp only [pE, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  obtain ⟨i₁, hi₁⟩ : ∃ i, i = c₁⁻¹ := ⟨_, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i, i = c₂⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = d⁻¹ := ⟨_, rfl⟩
  have dt : d * t = 1 := by rw [ht, mul_inv_cancel₀ hd]
  simp only [div_eq_mul_inv, ← inv_pow, ← hi₁, ← hi₂, ← ht]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ring
  · linear_combination (-2 * σ * w * i₁ * (z.1 - z'.1) + σ ^ 2 * t * (i₁ ^ 2 * (z.1 ^ 2 - z'.1 ^ 2) + i₂ ^ 2 * (z.2 ^ 2 - z'.2 ^ 2))) * dt
  · ring
  · ring
  · linear_combination (σ * (t * ν * i₁ * (z.1 - z'.1) + (1 + t * δ) * i₂ * (z.2 - z'.2))) * dt

theorem pE_lin {c₁ c₂ σ ν δ w t : ℝ} (z z' : ℝ × ℝ) :
    (((0, (z.1 - z'.1) * (-2 * σ * w / c₁ + σ ^ 2 * t * (z.1 + z'.1) / c₁ ^ 2) + (z.2 - z'.2) * (σ ^ 2 * t * (z.2 + z'.2) / c₂ ^ 2),
        0), 0, (z.1 - z'.1) * (σ * t * ν / c₁) + (z.2 - z'.2) * (σ * (1 + t * δ) / c₂)) : (ℝ × ℝ × ℝ) × ℝ × ℝ) =
      (z.1 - z'.1) • (((0, -2 * σ * w / c₁ + σ ^ 2 * t * (z.1 + z'.1) / c₁ ^ 2, 0), 0, σ * t * ν / c₁) : (ℝ × ℝ × ℝ) × ℝ × ℝ) +
        (z.2 - z'.2) • (((0, σ ^ 2 * t * (z.2 + z'.2) / c₂ ^ 2, 0), 0, σ * (1 + t * δ) / c₂) : (ℝ × ℝ × ℝ) × ℝ × ℝ) := by
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]

/-- **The coordinate of the velocity after the kick.** -/
theorem coord_close (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (c₁ c₂ M : ℝ) :
    ∃ K : ℝ, ∀ ρ ε : ℝ, 0 < ε → ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ d : ℝ, D₀ ≤ d → ∀ r P A B a α β Y k w ν δ : ℝ, |r| ≤ M → |P| ≤ M → |A| ≤ M → |B| ≤ M →
      |a| ≤ M → |α| ≤ M → |β| ≤ M → |Y| ≤ M → |k| ≤ M → |w| ≤ M → |ν| ≤ M → |δ| ≤ M →
      |d * SS (pE h σ R c₁ c₂ d r P A B a α β Y k w ν δ 0)| ≤ K ∧
      ∀ z z' : ℝ × ℝ, ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → |d * SS (pE h σ R c₁ c₂ d r P A B a α β Y k w ν δ z) -
        d * SS (pE h σ R c₁ c₂ d r P A B a α β Y k w ν δ z') - bv h σ R * σ / c₂ * (z.2 - z'.2)| ≤ ε * ‖z - z'‖ := by
  obtain ⟨L, H, eL⟩ := SS_strict h0 hσ hR
  obtain ⟨K, D₁, D11, h1⟩ := close0 H (gE_cont h σ c₁ c₂) (max 1 M)
  refine ⟨K, fun ρ ε hε => ?_⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = max 1 (max M ρ) := ⟨_, rfl⟩
  have m1 : 1 ≤ M' := by rw [hM']; exact le_max_left _ _
  have m2 : M ≤ M' := by rw [hM']; exact (le_max_left _ _).trans (le_max_right _ _)
  have m3 : ρ ≤ M' := by rw [hM']; exact (le_max_right _ _).trans (le_max_right _ _)
  -- `y = (1/d, w, ν, δ, z₁, z₁', z₂, z₂')`
  obtain ⟨D₂, D21, h2⟩ := close_box H (gE_cont h σ c₁ c₂)
    (G₁ := fun y : Fin 8 → ℝ => ((0, -2 * σ * y 1 / c₁ + σ ^ 2 * y 0 * (y 4 + y 5) / c₁ ^ 2, 0), 0, σ * y 0 * y 2 / c₁))
    (G₂ := fun y => ((0, σ ^ 2 * y 0 * (y 6 + y 7) / c₂ ^ 2, 0), 0, σ * (1 + y 0 * y 3) / c₂))
    (H₁ := fun y => bv h σ R * (σ * y 2 / c₁)) (H₂ := fun y => bv h σ R * (σ * y 3 / c₂))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) M' hε
  refine ⟨max D₁ D₂, D11.trans (le_max_left _ _), ?_⟩
  intro d hd r P A B a α β Y k w ν δ b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  have d1 : 1 ≤ d := (D11.trans (le_max_left _ _)).trans hd
  have d0 : 0 < d := by linarith
  have t1 : |d⁻¹| ≤ 1 := by rw [abs_inv, abs_of_pos d0]; exact inv_le_one_of_one_le₀ d1
  have mem : ∀ N : ℝ, 1 ≤ N → M ≤ N → ∀ z : ℝ × ℝ, |z.1| ≤ N → |z.2| ≤ N →
      ∀ i, |(![d⁻¹, r, P, A, B, a, α, β, Y, k, w, ν, δ, z.1, z.2] : Fin 15 → ℝ) i| ≤ N := fun N n1 n2 z hz1 hz2 =>
    bc (t1.trans n1) (bc (b1.trans n2) (bc (b2.trans n2) (bc (b3.trans n2) (bc (b4.trans n2) (bc (b5.trans n2) (bc (b6.trans n2)
      (bc (b7.trans n2) (bc (b8.trans n2) (bc (b9.trans n2) (bc (b10.trans n2) (bc (b11.trans n2) (bc (b12.trans n2)
      (bc hz1 (bc hz2 b0))))))))))))))
  refine ⟨?_, fun z z' hz hz' => ?_⟩
  · have := h1 d ((le_max_left _ _).trans hd) _ _ (mem _ (le_max_left _ _) (le_max_right _ _) 0 (by simp) (by simp))
      (pE_eq (h := h) (σ := σ) (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P A B a α β Y k w ν δ 0)
    rw [SS_base, mul_zero, sub_zero] at this
    exact this
  · have hz1 := hz
    have hz2 := hz'
    rw [Prod.norm_def, max_le_iff] at hz1 hz2
    have nd := le_refl ‖z - z'‖
    rw [Prod.norm_def (z - z'), max_le_iff] at nd
    have ed := pE_diff (h := h) (σ := σ) (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P A B a α β Y k w ν δ z z'
    have := h2 d ((le_max_right _ _).trans hd) _ _ _ _ ![d⁻¹, w, ν, δ, z.1, z'.1, z.2, z'.2] (z.1 - z'.1) (z.2 - z'.2)
      (bv h σ R * σ / c₂ * (z.2 - z'.2)) ‖z - z'‖ (mem M' m1 m2 z (hz1.1.trans m3) (hz1.2.trans m3))
      (mem M' m1 m2 z' (hz2.1.trans m3) (hz2.2.trans m3))
      (bc (t1.trans m1) (bc (b10.trans m2) (bc (b11.trans m2) (bc (b12.trans m2) (bc (hz1.1.trans m3) (bc (hz2.1.trans m3)
        (bc (hz1.2.trans m3) (bc (hz2.2.trans m3) b0))))))))
      (pE_eq (h := h) (σ := σ) (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P A B a α β Y k w ν δ z)
      (pE_eq (h := h) (σ := σ) (R := R) (c₁ := c₁) (c₂ := c₂) d0.ne' r P A B a α β Y k w ν δ z')
      (by
        rw [ed]
        exact pE_lin z z')
      (by
        rw [ed, eL]
        change _ = _ + d⁻¹ * ((z.1 - z'.1) * (bv h σ R * (σ * ν / c₁)) + (z.2 - z'.2) * (bv h σ R * (σ * δ / c₂)))
        ring) nd.1 nd.2
    exact this

end RTS.ObsClose
