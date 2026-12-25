import RTS.Bias.RadialTargets.KdkStepEnergy
import RTS.Bias.AveragedStep.GaussianSecondDifferences
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# One noisy DKD step, uniformly in the start (paper: `thm:averaged`(ii), `lem:onestep-noise`)

`e1 L t z b` is the energy error of one DKD step of size `t` from `z = (x, u)` when the kick field at the midpoint is `b`. For the noisy field
`b = (1 + τ)(s + σ ζ)/(D-1)` it is `t σ u·ζ + t² q(ζ) + O(t³)` (`e1_main`) with an error of at most exponential growth in `x`. In the mean of `e^{-e1}` over
`ζ ~ N(0, I)` the terms of the orders `t` and `t²` cancel, so `|E e^{-e1} - 1| ≤ t³ A e^{B|x|}` for all `x` (`mean_one`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasOne

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame AvgKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

/-- The energy error of one DKD step of size `t` from `z` when the kick field at the midpoint is `b`. -/
noncomputable def e1 (L : E → ℝ) (t : ℝ) (z : Phase E) (b : E) : ℝ :=
  L (z.1 + (t / 2) • (z.2 : E) + (t / 2) • (KK (t • b) z.2 : E)) - L z.1 + nn * log (ZK (t • b) z.2)

theorem e1_st (L : E → ℝ) (F : E → E) (t : ℝ) (z : Phase E) :
    L (st F (DKD t) z).1 - L z.1 + nn * lt F (DKD t) z = e1 L t z (F (z.1 + (t / 2) • (z.2 : E))) := by
  have h1 : (st F (DKD t) z).1 = z.1 + (t / 2) • (z.2 : E) + (t / 2) • (KK (t • F (z.1 + (t / 2) • (z.2 : E))) z.2 : E) := by
    simp only [st, DKD, List.map, run, act]
  have h2 : lt F (DKD t) z = log (ZK (t • F (z.1 + (t / 2) • (z.2 : E))) z.2) := by
    simp only [lt, DKD, List.map, tot, act, lz]; ring
  rw [h1, h2, e1]

/-- The part of the energy error that is linear or quadratic in the noise. -/
noncomputable def mn (t σ : ℝ) (s : E) (u : Dir E) (ζ : E) : ℝ :=
  t * σ * ⟪(u : E), ζ⟫ + t ^ 2 * (σ * nn⁻¹ / 2) * (⟪s, ζ⟫ - ⟪(u : E), s⟫ * ⟪(u : E), ζ⟫ + σ * (‖ζ‖ ^ 2 - ⟪(u : E), ζ⟫ ^ 2))

/-- The algebra behind `e1_main`: all terms up to the second order. -/
theorem main_alg {t τ σ θ c a b p r q : ℝ} (hc : nn * c = 1) (hθ : θ = t * (c * (1 + τ))) :
    -t * a - t / 2 * (θ * (p + σ * r)) + nn * (θ * (a + σ * b)) + nn / 2 * (θ ^ 2 * (p + 2 * σ * r + σ ^ 2 * q)) -
      (t * σ * b + t ^ 2 * (σ * c / 2) * (r + σ * q)) =
      t * τ * ((a + σ * b) + t * c / 2 * (σ * r + σ ^ 2 * q) + θ / 2 * (p + 2 * σ * r + σ ^ 2 * q)) := by
  have h1 : nn * θ = t * (1 + τ) := by rw [hθ]; linear_combination (t * (1 + τ)) * hc
  have h2 : nn * θ ^ 2 = t * (1 + τ) * θ := by rw [pow_two, ← mul_assoc, h1]
  have e : nn * (θ * (a + σ * b)) + nn / 2 * (θ ^ 2 * (p + 2 * σ * r + σ ^ 2 * q)) =
      t * (1 + τ) * (a + σ * b) + t * (1 + τ) * θ / 2 * (p + 2 * σ * r + σ ^ 2 * q) := by
    linear_combination (a + σ * b) * h1 + (p + 2 * σ * r + σ ^ 2 * q) / 2 * h2
  have e2 : t / 2 * (θ * (σ * r + σ ^ 2 * q)) = t ^ 2 * (σ * c / 2) * (r + σ * q) + t * τ * (t * c / 2 * (σ * r + σ ^ 2 * q)) := by
    rw [hθ]; ring
  linear_combination e + e2

/-- The remainder in `e1_main` as an identity. -/
theorem e1_id (Lx Ly Lv H1 H2 : ℝ) (s ζ : E) (u v : Dir E) {t τ σ c θ : ℝ} (hc : nn * c = 1) (cc : c = nn⁻¹) (hθ : θ = t * (c * (1 + τ))) {β w : E}
    (hβ : β = s + σ • ζ) (hw : w = θ • β) (Z : ℝ) :
    Lv - Lx + nn * Z - mn t σ s u ζ =
      (Lv - (Ly - t / 2 * ⟪s, (v : E)⟫ + (t / 2) ^ 2 / 2 * H1)) - (Lx - (Ly - t / 2 * -⟪s, (u : E)⟫ + (t / 2) ^ 2 / 2 * H2)) +
      (t / 2) ^ 2 / 2 * (H1 - H2) + nn * (Z - (⟪(u : E), w⟫ + 1 / 2 * (‖w‖ ^ 2 - ⟪(u : E), w⟫ ^ 2))) - t / 2 * ⟪s, (v : E) - u - tang w u⟫ +
      t * τ * (⟪(u : E), β⟫ + t * c / 2 * (⟪σ • ζ, β⟫ - ⟪(u : E), σ • ζ⟫ * ⟪(u : E), β⟫) + θ / 2 * (‖β‖ ^ 2 - ⟪(u : E), β⟫ ^ 2)) := by
  obtain ⟨a', ha'⟩ : ∃ a', a' = ⟪(u : E), s⟫ := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = ⟪(u : E), ζ⟫ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ‖s‖ ^ 2 - a' ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ⟪s, ζ⟫ - a' * b' := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ‖ζ‖ ^ 2 - b' ^ 2 := ⟨_, rfl⟩
  have iub : ⟪(u : E), β⟫ = a' + σ * b' := by rw [hβ, inner_add_right, inner_smul_right, ← ha', ← hb']
  have iuw : ⟪(u : E), w⟫ = θ * (a' + σ * b') := by rw [hw, inner_smul_right, iub]
  have isb : ⟪s, β⟫ = ‖s‖ ^ 2 + σ * ⟪s, ζ⟫ := by rw [hβ, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have nbb : ‖β‖ ^ 2 = ‖s‖ ^ 2 + 2 * σ * ⟪s, ζ⟫ + σ ^ 2 * ‖ζ‖ ^ 2 := by
    rw [hβ, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have isu : ⟪s, (u : E)⟫ = a' := by rw [ha', real_inner_comm]
  have ist : ⟪s, tang w u⟫ = θ * (p + σ * r) := by
    rw [tang, inner_sub_right, inner_smul_right, iuw, hw, inner_smul_right, isb, isu, hp, hr]; ring
  have nww : ‖w‖ ^ 2 - ⟪(u : E), w⟫ ^ 2 = θ ^ 2 * (p + 2 * σ * r + σ ^ 2 * q) := by
    rw [iuw, hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, nbb, hp, hr, hq]; ring
  have emn : mn t σ s u ζ = t * σ * b' + t ^ 2 * (σ * c / 2) * (r + σ * q) := by
    simp only [mn]; rw [← ha', ← hb', ← cc, hr, hq]
  have isv : ⟪s, (v : E)⟫ = ⟪s, (v : E) - u - tang w u⟫ + a' + θ * (p + σ * r) := by
    rw [← ist, ← isu, inner_sub_right, inner_sub_right]; ring
  have l1 : ⟪σ • ζ, β⟫ - ⟪(u : E), σ • ζ⟫ * ⟪(u : E), β⟫ = σ * r + σ ^ 2 * q := by
    rw [iub, hβ, inner_smul_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm s ζ, ← hb', hr, hq]
    simp only [conj_trivial]; ring
  have l2 : ‖β‖ ^ 2 - ⟪(u : E), β⟫ ^ 2 = p + 2 * σ * r + σ ^ 2 * q := by rw [iub, nbb, hp, hr, hq]; ring
  have alg := main_alg (E := E) (t := t) (τ := τ) (σ := σ) (θ := θ) (c := c) (a := a') (b := b') (p := p) (r := r) (q := q) hc hθ
  rw [l1, l2, iub, ← alg, nww, iuw, emn, isv, isu]
  generalize ⟪s, (v : E) - u - tang w u⟫ = d
  ring

/-- The last term of `e1_id`. -/
theorem last_term {β ξ : E} {u : Dir E} {Q t τ c θ X : ℝ} (nb : ‖β‖ ≤ Q) (nz : ‖ξ‖ ≤ Q) (t0 : 0 ≤ t) (t1 : t ≤ 1) (cp : 0 ≤ c) (c1 : c ≤ 1)
    (θ0 : 0 ≤ θ) (θ2 : θ ≤ 2) (X0 : 0 ≤ X) (τX : |τ| ≤ X * t ^ 2) :
    |t * τ * (⟪(u : E), β⟫ + t * c / 2 * (⟪ξ, β⟫ - ⟪(u : E), ξ⟫ * ⟪(u : E), β⟫) + θ / 2 * (‖β‖ ^ 2 - ⟪(u : E), β⟫ ^ 2))| ≤ t ^ 3 * (X * (Q + 2 * Q ^ 2)) := by
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans nb
  have n1 := abs_real_inner_le_norm (u : E) β
  have n2 := abs_real_inner_le_norm (u : E) ξ
  rw [norm_dir, one_mul] at n1 n2
  have f2 : |‖β‖ ^ 2 - ⟪(u : E), β⟫ ^ 2| ≤ Q ^ 2 := by
    have h2 := sq_le_sq' (abs_le.mp n1).1 (abs_le.mp n1).2
    have h3 := pow_le_pow_left₀ (norm_nonneg β) nb 2
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg ⟪(u : E), β⟫]
  have f3 : |⟪ξ, β⟫ - ⟪(u : E), ξ⟫ * ⟪(u : E), β⟫| ≤ 2 * Q ^ 2 := by
    have h1 := (abs_real_inner_le_norm ξ β).trans (mul_le_mul nz nb (norm_nonneg _) Q0)
    have h4 := mul_le_mul (n2.trans nz) (n1.trans nb) (abs_nonneg _) Q0
    rw [← abs_mul] at h4
    refine (abs_sub _ _).trans ?_
    linarith
  have tc : t * c / 2 ≤ 1 / 2 := by have := mul_le_mul t1 c1 cp zero_le_one; linarith
  have tc0 : 0 ≤ t * c / 2 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg t0]
  have h1 : |⟪(u : E), β⟫ + t * c / 2 * (⟪ξ, β⟫ - ⟪(u : E), ξ⟫ * ⟪(u : E), β⟫) + θ / 2 * (‖β‖ ^ 2 - ⟪(u : E), β⟫ ^ 2)| ≤ Q + 2 * Q ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    have h2 := abs_add_le ⟪(u : E), β⟫ (t * c / 2 * (⟪ξ, β⟫ - ⟪(u : E), ξ⟫ * ⟪(u : E), β⟫))
    rw [abs_mul (t * c / 2), abs_of_nonneg tc0] at h2
    rw [abs_mul (θ / 2), abs_of_nonneg (by positivity : 0 ≤ θ / 2)]
    have h3 : t * c / 2 * |⟪ξ, β⟫ - ⟪(u : E), ξ⟫ * ⟪(u : E), β⟫| ≤ 1 / 2 * (2 * Q ^ 2) := mul_le_mul tc f3 (abs_nonneg _) (by norm_num)
    have h4 : θ / 2 * |‖β‖ ^ 2 - ⟪(u : E), β⟫ ^ 2| ≤ 1 * Q ^ 2 := mul_le_mul (by linarith) f2 (abs_nonneg _) (by norm_num)
    linarith [n1.trans nb]
  calc t * |τ| * |_| ≤ t * (X * t ^ 2) * (Q + 2 * Q ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left τX t0) h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem tri6 (r₁ r₂ r₃ r₄ r₅ r₆ : ℝ) : |r₁ - r₂ + r₃ + r₄ - r₅ + r₆| ≤ |r₁| + |r₂| + |r₃| + |r₄| + |r₅| + |r₆| := by
  have h1 := abs_add_le (r₁ - r₂ + r₃ + r₄ - r₅) r₆
  have h2 := abs_sub (r₁ - r₂ + r₃ + r₄) r₅
  have h3 := abs_add_le (r₁ - r₂ + r₃) r₄
  have h4 := abs_add_le (r₁ - r₂) r₃
  have h5 := abs_sub r₁ r₂
  linarith

theorem cubes {Q : ℝ} (Q0 : 0 ≤ Q) : 1 ≤ (1 + Q) ^ 3 ∧ Q ≤ (1 + Q) ^ 3 ∧ Q ^ 2 ≤ (1 + Q) ^ 3 ∧ Q ^ 3 ≤ (1 + Q) ^ 3 := by
  have q2 : 0 ≤ Q ^ 2 := by positivity
  have q3 : 0 ≤ Q ^ 3 := by positivity
  have e : (1 + Q) ^ 3 = 1 + 3 * Q + 3 * Q ^ 2 + Q ^ 3 := by ring
  rw [e]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The sum of the six bounds. -/
theorem total {t G' M n X Q g : ℝ} (t0 : 0 ≤ t) (G0 : 0 ≤ G') (M0 : 0 ≤ M) (n0 : 0 ≤ n) (X0 : 0 ≤ X) (Q0 : 0 ≤ Q) (g1 : 1 ≤ g) :
    t ^ 3 * (G' * g) / 8 + t ^ 3 * (G' * g) / 8 + t ^ 3 * (M * Q) + t ^ 3 * (24 * n * Q ^ 3) + t ^ 3 * (4 * Q ^ 3) + t ^ 3 * (X * (Q + 2 * Q ^ 2)) ≤
      t ^ 3 * ((G' + M + 24 * n + 4 + 3 * X) * ((1 + Q) ^ 3 * g)) := by
  obtain ⟨P0, P1, P2, P3⟩ := cubes Q0
  obtain ⟨V, hV⟩ : ∃ V, V = (1 + Q) ^ 3 := ⟨_, rfl⟩
  rw [← hV] at P0 P1 P2 P3 ⊢
  have V0 : 0 ≤ V := by linarith
  have g0 : 0 ≤ g := by linarith
  have Vg : V ≤ V * g := le_mul_of_one_le_right V0 g1
  obtain ⟨U, hU⟩ : ∃ U, U = V * g := ⟨_, rfl⟩
  rw [← hU] at Vg ⊢
  have q1 : G' * g ≤ G' * U := mul_le_mul_of_nonneg_left (by rw [hU]; exact le_mul_of_one_le_left g0 P0) G0
  have q2 : M * Q ≤ M * U := mul_le_mul_of_nonneg_left (P1.trans Vg) M0
  have q3 : 24 * n * Q ^ 3 ≤ 24 * n * U := mul_le_mul_of_nonneg_left (P3.trans Vg) (by positivity)
  have q5 : X * (Q + 2 * Q ^ 2) ≤ X * (3 * U) := mul_le_mul_of_nonneg_left (by linarith) X0
  have q0 : 0 ≤ G' * g := by positivity
  have sum : G' * g / 8 + G' * g / 8 + M * Q + 24 * n * Q ^ 3 + 4 * Q ^ 3 + X * (Q + 2 * Q ^ 2) ≤ (G' + M + 24 * n + 4 + 3 * X) * U := by
    have e : (G' + M + 24 * n + 4 + 3 * X) * U = G' * U + M * U + 24 * n * U + 4 * U + X * (3 * U) := by ring
    rw [e]; linarith [P3.trans Vg]
  calc _ = t ^ 3 * (G' * g / 8 + G' * g / 8 + M * Q + 24 * n * Q ^ 3 + 4 * Q ^ 3 + X * (Q + 2 * Q ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sum (by positivity)

/-- The sizes of the field and of the kick. -/
theorem sizes {s ζ : E} {A₁ Sg e σ : ℝ} (A0 : 0 ≤ A₁) (Sg0 : 0 ≤ Sg) (e1 : 1 ≤ e) (hs : ‖s‖ ≤ A₁ * e) (hσ : |σ| ≤ Sg) :
    ‖s‖ ≤ (A₁ + Sg) * (e * (1 + ‖ζ‖)) ∧ ‖σ • ζ‖ ≤ (A₁ + Sg) * (e * (1 + ‖ζ‖)) ∧ ‖s + σ • ζ‖ ≤ (A₁ + Sg) * (e * (1 + ‖ζ‖)) := by
  have z0 := norm_nonneg ζ
  have e0 : 0 ≤ e := by linarith
  have eN : e ≤ e * (1 + ‖ζ‖) := le_mul_of_one_le_right e0 (by linarith)
  have eN' : ‖ζ‖ ≤ e * (1 + ‖ζ‖) := by nlinarith
  have h1 : ‖s‖ ≤ A₁ * (e * (1 + ‖ζ‖)) := hs.trans (mul_le_mul_of_nonneg_left eN A0)
  have h2 : ‖σ • ζ‖ ≤ Sg * (e * (1 + ‖ζ‖)) := by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hσ eN' z0 Sg0
  have p1 : 0 ≤ A₁ * (e * (1 + ‖ζ‖)) := by positivity
  have p2 : 0 ≤ Sg * (e * (1 + ‖ζ‖)) := by positivity
  rw [add_mul]
  exact ⟨by linarith, by linarith, (norm_add_le _ _).trans (add_le_add h1 h2)⟩

variable [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

theorem cod_facts (hD : 2 ≤ Module.finrank ℝ E) : 0 < nn ∧ 0 < nn⁻¹ ∧ nn⁻¹ ≤ 1 ∧ nn * nn⁻¹ = 1 := by
  have cn := cod_ne hD
  have c0 : (0 : ℝ) < cod E := by positivity
  exact ⟨c0, inv_pos.mpr c0, Nat.cast_inv_le_one _, mul_inv_cancel₀ cn⟩

/-- The energy error of one noisy step up to the third order, with explicit growth in the start and in the noise. -/
theorem e1_main (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {Sg X : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ τ, |τ| ≤ 1 → |τ| ≤ X * t ^ 2 → ∀ σ, |σ| ≤ Sg → ∀ (z : Phase E) (ζ : E),
      |e1 L t z ((nn⁻¹ * (1 + τ)) • (scr L (z.1 + (t / 2) • (z.2 : E)) + σ • ζ)) - mn t σ (scr L (z.1 + (t / 2) • (z.2 : E))) z.2 ζ| ≤
        t ^ 3 * (A * exp (B * ‖z.1‖) * (1 + ‖ζ‖) ^ 3) := by
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  have M0 := h.M0
  have G0 := h.G0
  have g0 := h.g0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = ‖scr L 0‖ + 2 * M := ⟨_, rfl⟩
  have A0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = nn⁻¹ := ⟨_, rfl⟩
  rw [← hc] at cp c1 cc ⊢
  refine ⟨(Γ * exp γ + M + 24 * nn + 4 + 3 * X) * (1 + (A₁ + Sg)) ^ 3, 3 + γ, by positivity, by positivity, fun t t0 t1 τ τ1 τX σ hσ z ζ => ?_⟩
  obtain ⟨x, u⟩ := z
  obtain ⟨y, hy⟩ : ∃ y : E, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : E, s = scr L y := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : E, β = s + σ • ζ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = t * (c * (1 + τ)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = θ • β := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Dir E, v = KK w u := ⟨_, rfl⟩
  have ew : t • ((c * (1 + τ)) • (s + σ • ζ)) = w := by rw [hw, hθ, hβ, smul_smul]
  have goal_e : e1 L t (x, u) ((c * (1 + τ)) • (scr L (x + (t / 2) • (u : E)) + σ • ζ)) = L (y + (t / 2) • (v : E)) - L x + nn * log (ZK w u) := by
    simp only [e1]; rw [← hy, ← hs, ew, ← hv]
  change |e1 L t (x, u) ((c * (1 + τ)) • (scr L (x + (t / 2) • (u : E)) + σ • ζ)) - mn t σ (scr L (x + (t / 2) • (u : E))) u ζ| ≤
    t ^ 3 * (_ * exp ((3 + γ) * ‖x‖) * (1 + ‖ζ‖) ^ 3)
  rw [goal_e, ← hy, ← hs]
  clear goal_e ew
  have tau := abs_le.mp τ1
  have th : |t / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have dy : ‖y - x‖ ≤ 1 := by
    rw [hy, add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]; exact th
  obtain ⟨b1, b2⟩ := h.size x y dy
  rw [← hA₁, ← hs] at b1
  obtain ⟨e, he⟩ : ∃ e, e = exp ‖x‖ := ⟨_, rfl⟩
  have e1' : 1 ≤ e := by rw [he]; exact one_le_exp (norm_nonneg x)
  rw [← he] at b1
  obtain ⟨ns, nz, nb⟩ := sizes (ζ := ζ) A0 Sg0 e1' b1 hσ
  rw [← hβ] at nb
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (A₁ + Sg) * (e * (1 + ‖ζ‖)) := ⟨_, rfl⟩
  rw [← hQ] at ns nz nb
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans ns
  have θ0 : 0 ≤ θ := by rw [hθ]; exact mul_nonneg t0 (mul_nonneg cp.le (by linarith [tau.1]))
  have θ2 : θ ≤ 2 * t := by
    rw [hθ]
    have h1 : c * (1 + τ) ≤ 1 * 2 := mul_le_mul c1 (by linarith [tau.2]) (by linarith [tau.1]) (by norm_num)
    calc t * (c * (1 + τ)) ≤ t * (1 * 2) := mul_le_mul_of_nonneg_left h1 t0
      _ = 2 * t := by ring
  have nw : ‖w‖ ≤ 2 * t * Q := by
    rw [hw, norm_smul, Real.norm_of_nonneg θ0]
    exact mul_le_mul θ2 nb (norm_nonneg _) (by positivity)
  have w0 := norm_nonneg w
  -- expansions
  have k := kick_left w u
  have T1 := h.taylor y (norm_dir v) th
  have T2 := h.taylor y (v := -(u : E)) (by rw [norm_neg, norm_dir]) th
  have ex : y + (t / 2) • -(u : E) = x := by rw [hy]; module
  rw [ex, map_neg, inner_neg_right, inner_neg_neg] at T2
  rw [← hs] at T1 T2
  have qd := sym_quad (Hess L y) (h.hess y) (norm_dir u) (norm_dir v)
  have dv : ‖(v : E) - u‖ ≤ ‖w‖ := by rw [hv]; exact (kick_est w u).1
  have dv2 : ‖(v : E) - u - tang w u‖ ≤ 2 * ‖w‖ ^ 2 := by rw [hv]; exact (kick_est w u).2.1
  have sd : |⟪s, (v : E) - u - tang w u⟫| ≤ Q * (2 * ‖w‖ ^ 2) := (abs_real_inner_le_norm _ _).trans (mul_le_mul ns dv2 (norm_nonneg _) Q0)
  rw [e1_id (E := E) (L x) (L y) (L (y + (t / 2) • (v : E))) ⟪Hess L y v, (v : E)⟫ ⟪Hess L y u, (u : E)⟫ s ζ u v cc hc hθ hβ hw (log (ZK w u))]
  have B6 := last_term (u := u) nb nz t0 t1 cp.le c1 θ0 (by linarith : θ ≤ 2) X0 τX
  -- bounds of the six terms
  have G' : 0 ≤ Γ * exp (γ * ‖y‖) := by positivity
  have t3 : 0 ≤ t ^ 3 := by positivity
  obtain ⟨g, hg⟩ : ∃ g, g = exp (γ * ‖x‖) := ⟨_, rfl⟩
  have g1 : 1 ≤ g := by rw [hg]; exact one_le_exp (by positivity)
  rw [← hg] at b2
  have a3 : |t / 2| ^ 3 = t ^ 3 / 8 := by rw [abs_of_nonneg (by linarith)]; ring
  rw [a3] at T1 T2
  have w3 : ‖w‖ ^ 3 ≤ 8 * t ^ 3 * Q ^ 3 := (pow_le_pow_left₀ w0 nw 3).trans (le_of_eq (by ring))
  have w2 : ‖w‖ ^ 2 ≤ 4 * t ^ 2 * Q ^ 2 := (pow_le_pow_left₀ w0 nw 2).trans (le_of_eq (by ring))
  have B0 : Γ * exp (γ * ‖y‖) * (t ^ 3 / 8) ≤ t ^ 3 * (Γ * exp γ * g) / 8 := by
    calc _ ≤ Γ * (exp γ * g) * (t ^ 3 / 8) := by gcongr
      _ = _ := by ring
  have B3 : |(t / 2) ^ 2 / 2 * (⟪Hess L y v, (v : E)⟫ - ⟪Hess L y u, (u : E)⟫)| ≤ t ^ 3 * (M * Q) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t / 2) ^ 2 / 2)]
    have h1 : |⟪Hess L y v, (v : E)⟫ - ⟪Hess L y u, (u : E)⟫| ≤ 2 * M * (2 * t * Q) :=
      qd.trans (mul_le_mul_of_nonneg_left (dv.trans nw) (by positivity))
    have h2 : 0 ≤ t ^ 3 * (M * Q) := by positivity
    calc _ ≤ (t / 2) ^ 2 / 2 * (2 * M * (2 * t * Q)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t ^ 3 * (M * Q) / 2 := by ring
      _ ≤ _ := half_le_self h2
  have B4 : |nn * (log (ZK w u) - (⟪(u : E), w⟫ + 1 / 2 * (‖w‖ ^ 2 - ⟪(u : E), w⟫ ^ 2)))| ≤ t ^ 3 * (24 * nn * Q ^ 3) := by
    rw [abs_mul, abs_of_pos c0]
    calc _ ≤ nn * (3 * (8 * t ^ 3 * Q ^ 3)) := mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left w3 (by norm_num))) c0.le
      _ = _ := by ring
  have B5 : |t / 2 * ⟪s, (v : E) - u - tang w u⟫| ≤ t ^ 3 * (4 * Q ^ 3) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 2)]
    calc _ ≤ t / 2 * (Q * (2 * (4 * t ^ 2 * Q ^ 2))) := mul_le_mul_of_nonneg_left (sd.trans (by gcongr)) (by positivity)
      _ = _ := by ring
  refine (tri6 _ _ _ _ _ _).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (T1.trans B0) (T2.trans B0)) B3) B4) B5) B6).trans ?_
  refine (total t0 (by positivity : 0 ≤ Γ * exp γ) M0.le c0.le X0 Q0 g1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ t3
  have z0 := norm_nonneg ζ
  have PQ : (1 + Q) ^ 3 ≤ (1 + (A₁ + Sg)) ^ 3 * (e ^ 3 * (1 + ‖ζ‖) ^ 3) := by
    have : 1 + Q ≤ (1 + (A₁ + Sg)) * (e * (1 + ‖ζ‖)) := by
      rw [add_mul, one_mul, ← hQ]
      have : 1 ≤ e * (1 + ‖ζ‖) := one_le_mul_of_one_le_of_one_le e1' (by linarith)
      linarith
    calc _ ≤ ((1 + (A₁ + Sg)) * (e * (1 + ‖ζ‖))) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = _ := by ring
  have ee : exp ((3 + γ) * ‖x‖) = e ^ 3 * g := by
    rw [he, hg, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [ee]
  calc (Γ * exp γ + M + 24 * nn + 4 + 3 * X) * ((1 + Q) ^ 3 * g) ≤
        (Γ * exp γ + M + 24 * nn + 4 + 3 * X) * ((1 + (A₁ + Sg)) ^ 3 * (e ^ 3 * (1 + ‖ζ‖) ^ 3) * g) := by gcongr
    _ = _ := by ring

end RTS.BiasOne
