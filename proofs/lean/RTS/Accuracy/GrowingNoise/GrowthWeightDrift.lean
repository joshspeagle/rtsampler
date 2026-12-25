import RTS.Accuracy.GrowingNoise.GrowthWeight

/-!
# The drift of the weight in one step, for score noise of linear growth (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.GrowEnergy

open GrowDrift GrowAverage GrowWeight

/-- What the algorithm uses at one step size `h`: potential, force, noise of a batch and damping of a batch. The noise
grows at most linearly, and at `‖y‖ ≥ 1 / h` its mean square is small against the square of the force. -/
structure Model {E β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype β] [MeasurableSpace β]
    (U : E → ℝ) (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (ν : Measure β)
    (h δ α ζ Λ cU CU CY Cn ρ₀ : ℝ) : Prop where
  lo : ∀ y, cU * ‖y‖ ^ 2 ≤ U y
  up : ∀ y, U y ≤ CU * (1 + ‖y‖ ^ 2)
  desc : ∀ y d, U (y + d) ≤ U y - ⟪s y, d⟫ + Λ * ‖d‖ ^ 2
  inw : ∀ y, ⟪y, s y⟫ ≤ -α * ‖y‖ ^ 2 + ζ
  k1 : ∀ b y v, ‖v - K b y v‖ ^ 2 ≤ (1 - δ) * ⟪v, v - K b y v⟫
  k2 : ∀ b y v, ‖v - K b y v‖ ^ 2 ≤ CY * h ^ 2 * (1 + ‖y‖ ^ 2) * ⟪v, v - K b y v⟫
  mean : ∀ y, ∑ b, ν.real {b} • n b y = 0
  grow : ∀ b y, ‖n b y‖ ≤ Cn * (1 + ‖y‖)
  small : ∀ y, h ^ 2 * ∑ b, ν.real {b} * ‖n b y‖ ^ 2 ≤ ρ₀ * (1 + h ^ 2 * ‖y‖ ^ 2)

section scalar

/-- The noise is dominated by the force and the cross term. `x = ‖y‖ ^ 2`, `S = h² ‖s‖²`, `B = h² E ‖n‖²`. -/
theorem noise_le {h α ζ ε ρ₀ Cn x S B k : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (ε0 : 0 < ε) (α0 : 0 < α) (z0 : 0 ≤ ζ)
    (x0 : 0 ≤ x) (k0 : 0 ≤ k) (r1 : k * ρ₀ ≤ α * ε / 32) (r2 : k * ρ₀ ≤ 3 * α ^ 2 / 32)
    (hC : 2 * k * Cn ^ 2 * h ≤ α * ε / 32)
    (hS : h ^ 2 * (3 / 4 * α ^ 2 * x - α * ζ) ≤ S) (B1 : B ≤ ρ₀ * (1 + h ^ 2 * x))
    (B2 : B ≤ 2 * Cn ^ 2 * h ^ 2 * (1 + x)) :
    k * B ≤ 1 / 8 * S + α / 16 * (h * (ε / (1 + h * x) * x)) + (2 * k * Cn ^ 2 + α * ζ / 8) * h := by
  have hx : 0 ≤ h * x := by positivity
  have p : 0 < 1 + h * x := by positivity
  have hh : h ^ 2 ≤ h := by nlinarith
  have q0 : 0 ≤ α * ζ / 8 := by positivity
  have q1 : h ^ 2 * (α * ζ / 8) ≤ h * (α * ζ / 8) := by gcongr
  have q2 : 2 * k * Cn ^ 2 * h ^ 2 ≤ 2 * k * Cn ^ 2 * h := by gcongr
  rcases le_total (h * x) 1 with hc | hc
  · have a : ε * (h * x) / 2 ≤ h * (ε / (1 + h * x) * x) := by
      rw [show h * (ε / (1 + h * x) * x) = ε * (h * x) / (1 + h * x) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) p (by linarith)
    have b : 2 * k * Cn ^ 2 * h * (h * x) ≤ α * ε / 32 * (h * x) := by gcongr
    have c : 0 ≤ h ^ 2 * (3 / 4 * α ^ 2 * x) := by positivity
    have d := mul_le_mul_of_nonneg_left a α0.le
    have e := mul_le_mul_of_nonneg_left B2 k0
    linarith
  · have a : ε / 2 ≤ h * (ε / (1 + h * x) * x) := by
      rw [show h * (ε / (1 + h * x) * x) = ε * (h * x) / (1 + h * x) by field_simp, div_le_div_iff₀ two_pos p]
      nlinarith
    have b : k * ρ₀ * (h ^ 2 * x) ≤ 3 * α ^ 2 / 32 * (h ^ 2 * x) := by gcongr
    have c : 0 ≤ 2 * k * Cn ^ 2 * h := by positivity
    have d := mul_le_mul_of_nonneg_left a α0.le
    have e := mul_le_mul_of_nonneg_left B1 k0
    linarith

/-- The dissipation bounds `min (h V) 1 + h (h V)`. -/
theorem diss {h ε a₁ a₂ a₃ C x y V : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (ε0 : 0 < ε) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) (C1 : 1 ≤ C) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hV : V ≤ C * (1 + x + y)) :
    min (a₁ / 2) (min a₂ (a₃ * ε / 4)) / C * (min (h * V) 1 + h * (h * V)) ≤
      a₁ * (h * y) + a₂ * (h ^ 2 * x) + a₃ * (h * (ε / (1 + h * x) * x)) + 2 * (a₁ + a₂ + a₃ * ε) * h := by
  obtain ⟨c, hc⟩ : ∃ c, c = min (a₁ / 2) (min a₂ (a₃ * ε / 4)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c ≤ a₁ / 2 := by rw [hc]; exact min_le_left _ _
  have c2 : c ≤ a₂ := by rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _)
  have c3 : c ≤ a₃ * ε / 4 := by rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _)
  rw [← hc]
  have hx : 0 ≤ h * x := by positivity
  have p : 0 < 1 + h * x := by positivity
  -- the last term
  have t3 : a₃ * ε / 2 * min (h * x) 1 ≤ a₃ * (h * (ε / (1 + h * x) * x)) := by
    rw [show a₃ * (h * (ε / (1 + h * x) * x)) = a₃ * ε * ((h * x) / (1 + h * x)) by field_simp,
      show a₃ * ε / 2 * min (h * x) 1 = a₃ * ε * (min (h * x) 1 / 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ two_pos p]
    rcases le_total (h * x) 1 with q | q
    · rw [min_eq_left q]; gcongr; linarith
    · rw [min_eq_right q]; linarith
  have m1 : min (h * V) 1 ≤ C * (h + h * y + min (h * x) 1) := by
    rcases le_total (h * x) 1 with q | q
    · rw [min_eq_left q]
      calc min (h * V) 1 ≤ h * V := min_le_left _ _
        _ ≤ h * (C * (1 + x + y)) := by gcongr
        _ = _ := by ring
    · rw [min_eq_right q]
      calc min (h * V) 1 ≤ 1 := min_le_right _ _
        _ ≤ C * 1 := by linarith
        _ ≤ _ := by gcongr; nlinarith [mul_nonneg h0.le y0]
  have m2 : h * (h * V) ≤ C * (h + h * y + h ^ 2 * x) := by
    calc h * (h * V) ≤ h * (h * (C * (1 + x + y))) := by gcongr
      _ = C * (h ^ 2 + h ^ 2 * y + h ^ 2 * x) := by ring
      _ ≤ _ := by
        have : h ^ 2 ≤ h := by nlinarith
        gcongr
  have C0 : 0 < C := by linarith
  calc c / C * (min (h * V) 1 + h * (h * V)) ≤
        c / C * (C * (h + h * y + min (h * x) 1) + C * (h + h * y + h ^ 2 * x)) := by gcongr
    _ = 2 * c * h + 2 * c * (h * y) + c * min (h * x) 1 + c * (h ^ 2 * x) := by field_simp; ring
    _ ≤ 2 * (a₁ + a₂ + a₃ * ε) * h + a₁ * (h * y) + a₃ * ε / 2 * min (h * x) 1 + a₂ * (h ^ 2 * x) := by
        have : 0 ≤ min (h * x) 1 := le_min hx zero_le_one
        have h2 : 0 ≤ a₃ * ε := by positivity
        gcongr <;> linarith
    _ ≤ _ := by linarith

theorem exp_neg_le {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : exp (-x) ≤ 1 - x / 2 := by
  have a : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  have b : exp (-x) ≤ 1 / (1 + x) := by rw [exp_neg, ← one_div]; gcongr
  refine b.trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem exp_le_lin {x : ℝ} (x0 : 0 ≤ x) : exp x ≤ 1 + x * exp x := by
  have := add_one_le_exp (-x)
  have h := exp_pos x
  have : (1 - x) * exp x ≤ 1 := by
    calc (1 - x) * exp x ≤ exp (-x) * exp x := by gcongr; linarith
      _ = 1 := by rw [← exp_add]; simp
  linarith

/-- From the exponent to a contraction up to a constant. -/
theorem close {θ c₀ C : ℝ} (θ0 : 0 < θ) (hc : 0 < c₀) (C0 : 0 ≤ C) : ∃ h₁, 0 < h₁ ∧ h₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧
    ∀ h, 0 < h → h ≤ h₁ → ∀ V, 0 ≤ V → ∀ G, G ≤ -(c₀ * (min (h * V) 1 + h * (h * V))) + C * h →
      wt θ h V * exp (θ / (1 + h * V) * G) ≤ (1 - c₁ * h) * wt θ h V + D * h := by
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = (C + c₀) / c₀ := ⟨_, rfl⟩
  have V00 : 0 < V₀ := by rw [hV₀]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = θ * c₀ / 2 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  refine ⟨min 1 (min (1 / V₀) (1 / (θ * c₀))), by positivity, min_le_left _ _, c₁, c10,
    exp (θ * V₀) * (θ * C * exp (θ * C) + c₁), by positivity, fun h h0 hh V hV G hG => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : h * V₀ ≤ 1 := (le_div_iff₀ V00).mp (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 : h * (θ * c₀) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have p : 0 < 1 + h * V := by positivity
  have w0 := wt_pos (θ := θ) h0 hV
  rcases le_total V₀ V with hc' | hc'
  · -- far out
    have m : h * V₀ ≤ min (h * V) 1 := le_min (by gcongr) h2
    have e : c₀ * V₀ = C + c₀ := by rw [hV₀]; field_simp
    have g : G ≤ -(c₀ * h) * (1 + h * V) := by nlinarith [mul_le_mul_of_nonneg_left m hc.le]
    have k : θ / (1 + h * V) * G ≤ -(h * (θ * c₀)) := by
      calc _ ≤ θ / (1 + h * V) * (-(c₀ * h) * (1 + h * V)) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ wt θ h V * exp (-(h * (θ * c₀))) := by gcongr
      _ ≤ wt θ h V * (1 - h * (θ * c₀) / 2) := by gcongr; exact exp_neg_le (by positivity) h3
      _ = (1 - c₁ * h) * wt θ h V := by rw [hc₁]; ring
      _ ≤ _ := by linarith [show 0 ≤ exp (θ * V₀) * (θ * C * exp (θ * C) + c₁) * h by positivity]
  · -- in a bounded set
    have wV : wt θ h V ≤ exp (θ * V₀) := (wt_le_exp h0 θ0.le hV).trans (exp_le_exp.mpr (by gcongr))
    have g : G ≤ C * h := by
      have : 0 ≤ c₀ * (min (h * V) 1 + h * (h * V)) := by
        have : 0 ≤ min (h * V) 1 := le_min (by positivity) zero_le_one
        positivity
      linarith
    have k : θ / (1 + h * V) * G ≤ θ * (C * h) := by
      calc _ ≤ θ / (1 + h * V) * (C * h) := by gcongr
        _ ≤ _ := by gcongr; exact div_le_self θ0.le (by nlinarith [mul_nonneg h0.le hV])
    have l : exp (θ * (C * h)) ≤ 1 + θ * C * exp (θ * C) * h := by
      refine (exp_le_lin (by positivity)).trans ?_
      have : exp (θ * (C * h)) ≤ exp (θ * C) := exp_le_exp.mpr (by
        calc θ * (C * h) ≤ θ * (C * 1) := by gcongr
          _ = _ := by ring)
      calc _ ≤ 1 + θ * (C * h) * exp (θ * C) := by gcongr
        _ = _ := by ring
    calc _ ≤ wt θ h V * (1 + θ * C * exp (θ * C) * h) := by gcongr; exact (exp_le_exp.mpr k).trans l
      _ = (1 - c₁ * h) * wt θ h V + wt θ h V * ((θ * C * exp (θ * C) + c₁) * h) := by ring
      _ ≤ (1 - c₁ * h) * wt θ h V + exp (θ * V₀) * ((θ * C * exp (θ * C) + c₁) * h) := by gcongr
      _ = _ := by ring

end scalar

section main
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem be_sq {h c σ γ₂ ε A δ : ℝ} {v e s n b : E} (h0 : 0 < h) (c0 : 0 ≤ c) (c1 : c ≤ 1) (g2 : σ ^ 2 ≤ γ₂ * h)
    (δ0 : 0 < δ) (δ1 : δ < 1) (k1 : ‖e‖ ^ 2 ≤ (1 - δ) * ⟪v, e⟫) (b1 : ‖b‖ ^ 2 ≤ ε * A) : ‖be h c σ v e s n b‖ ^ 2 ≤
      36 * γ₂ * (h * ‖v‖ ^ 2) + 39 * γ₂ * h * (h ^ 2 * ‖s‖ ^ 2) + 36 * γ₂ * h * (h ^ 2 * ‖n‖ ^ 2) +
        12 * γ₂ * ε * (h * A) := by
  have up := vk_up (s := s) (n := n) h0 k1 δ0 δ1
  obtain ⟨g, hg⟩ : ∃ g, g = vk h v e s n := ⟨_, rfl⟩
  rw [← hg] at up
  rw [be, ← hg]
  have a : ‖(2 * c * σ) • g - (h * σ) • s + (2 * σ) • b‖ ≤ 2 * |σ| * ‖g‖ + h * |σ| * ‖s‖ + 2 * |σ| * ‖b‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c)]
      have : 2 * c * |σ| ≤ 2 * 1 * |σ| := by gcongr
      gcongr; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  have γh : 0 ≤ γ₂ * h := (sq_nonneg σ).trans g2
  calc _ ≤ (2 * |σ| * ‖g‖ + h * |σ| * ‖s‖ + 2 * |σ| * ‖b‖) ^ 2 := by gcongr
    _ ≤ 3 * ((2 * |σ| * ‖g‖) ^ 2 + (h * |σ| * ‖s‖) ^ 2 + (2 * |σ| * ‖b‖) ^ 2) := by
        nlinarith [sq_nonneg (2 * |σ| * ‖g‖ - h * |σ| * ‖s‖), sq_nonneg (2 * |σ| * ‖g‖ - 2 * |σ| * ‖b‖),
          sq_nonneg (h * |σ| * ‖s‖ - 2 * |σ| * ‖b‖)]
    _ = 3 * σ ^ 2 * (4 * ‖g‖ ^ 2 + h ^ 2 * ‖s‖ ^ 2 + 4 * ‖b‖ ^ 2) := by
        simp only [mul_pow, sq_abs]; ring
    _ ≤ 3 * (γ₂ * h) * (4 * (3 * (‖v‖ ^ 2 + h ^ 2 * ‖s‖ ^ 2 + h ^ 2 * ‖n‖ ^ 2)) + h ^ 2 * ‖s‖ ^ 2 + 4 * (ε * A)) := by
        gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The state after a kick with batch `b`, a refresh and a drift, in midpoint coordinates. -/
noncomputable def nx (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h c σ : ℝ) (b : β) (y v ξ : E) : E × E :=
  (y + (h / 2) • (vk h v (v - K b y v) (s y) (n b y) + vr h c σ v (v - K b y v) (s y) (n b y) ξ),
    vr h c σ v (v - K b y v) (s y) (n b y) ξ)

theorem ratio {x r T : ℝ} (r0 : 0 < r) (T0 : 0 < T) (h : x / r ≤ T) : 1 / T * x ≤ r := by
  rw [div_le_iff₀ r0] at h
  rw [one_div, inv_mul_le_iff₀ T0]; linarith

end main

end RTS.GrowEnergy
