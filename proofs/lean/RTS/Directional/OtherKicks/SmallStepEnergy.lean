import Mathlib

/-!
# An energy for the linear dynamics with friction (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`)

The target is `N(m, H⁻¹)`, and `flow H γ` is the linear dynamics with friction, `x' = v` and `v' = -γ v - H x`. The energy of a state `w = (x, v)` is
the quadratic form `x · H x + |v|² + δ x · v` with a small number `δ`.

* `energy_low`: the energy is at least a multiple of `|w|²`.
* `energy_decay`: the dynamics lowers the energy at the rate `δ / 3`.
* `energy_step`: a step that follows the dynamics up to a vector of length `ρ |w|` lowers the energy at this rate up to terms of the order `h² + ρ`.
* `energy_young`: an inequality for the energy of a sum of two states.
-/

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E →L[ℝ] E} {γ δ a : ℝ}

/-- The linear dynamics with friction, `x' = v` and `v' = -γ v - H x`. -/
def flow (H : E →L[ℝ] E) (γ : ℝ) (w : E × E) : E × E := (w.2, -(γ • w.2) - H w.1)

/-- The energy with a cross term. -/
noncomputable def energy (H : E →L[ℝ] E) (δ : ℝ) (w : E × E) : ℝ := ⟪H w.1, w.1⟫ + ‖w.2‖ ^ 2 + δ * ⟪w.1, w.2⟫

/-- The bilinear form of the energy. -/
noncomputable def pairing (H : E →L[ℝ] E) (δ : ℝ) (w u : E × E) : ℝ :=
  ⟪H w.1, u.1⟫ + ⟪w.2, u.2⟫ + δ / 2 * (⟪w.1, u.2⟫ + ⟪u.1, w.2⟫)

theorem energy_add (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (w u : E × E) :
    energy H δ (w + u) = energy H δ w + 2 * pairing H δ w u + energy H δ u := by
  have e1 : ⟪H u.1, w.1⟫ = ⟪H w.1, u.1⟫ := by rw [sym, real_inner_comm]
  simp only [energy, pairing, Prod.fst_add, Prod.snd_add, map_add, inner_add_left, inner_add_right, norm_add_sq_real, e1]
  ring

theorem energy_self (w : E × E) : energy H δ w = pairing H δ w w := by
  simp only [energy, pairing, real_inner_self_eq_norm_sq]; ring

theorem pairing_add (w u : E × E) (h : ℝ) (d : E × E) : pairing H δ w (h • u + d) = h * pairing H δ w u + pairing H δ w d := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left]
  ring

theorem pairing_le (δ0 : 0 ≤ δ) (w u : E × E) : |pairing H δ w u| ≤ (‖H‖ + 1 + δ) * (‖w‖ * ‖u‖) := by
  have w1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have w2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have u1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have u2 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  have a : |⟪H w.1, u.1⟫| ≤ ‖H‖ * ‖w‖ * ‖u‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((H.le_opNorm _).trans (by gcongr)) u1 (norm_nonneg _) (by positivity))
  have b : |⟪w.2, u.2⟫| ≤ ‖w‖ * ‖u‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have c : |⟪w.1, u.2⟫| ≤ ‖w‖ * ‖u‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have d : |⟪u.1, w.2⟫| ≤ ‖w‖ * ‖u‖ := (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr)
  have s : |δ / 2 * (⟪w.1, u.2⟫ + ⟪u.1, w.2⟫)| ≤ δ * (‖w‖ * ‖u‖) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have t := mul_le_mul_of_nonneg_left ((abs_add_le ⟪w.1, u.2⟫ ⟪u.1, w.2⟫).trans (add_le_add c d)) (by positivity : 0 ≤ δ / 2)
    linarith
  calc |pairing H δ w u| ≤ |⟪H w.1, u.1⟫ + ⟪w.2, u.2⟫| + |δ / 2 * (⟪w.1, u.2⟫ + ⟪u.1, w.2⟫)| := abs_add_le _ _
    _ ≤ |⟪H w.1, u.1⟫| + |⟪w.2, u.2⟫| + |δ / 2 * (⟪w.1, u.2⟫ + ⟪u.1, w.2⟫)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith

theorem energy_le (δ0 : 0 ≤ δ) (w : E × E) : energy H δ w ≤ (‖H‖ + 1 + δ) * ‖w‖ ^ 2 := by
  rw [energy_self, pow_two]; exact (le_abs_self _).trans (pairing_le δ0 w w)

theorem prod_norm_sq (w : E × E) : ‖w‖ ^ 2 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases max_choice ‖w.1‖ ‖w.2‖ with e | e <;> rw [e] <;> nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]

theorem flow_norm_le (hγ : 0 ≤ γ) (w : E × E) : ‖flow H γ w‖ ≤ (1 + γ + ‖H‖) * ‖w‖ := by
  have w1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have w2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have n0 : 0 ≤ ‖w‖ := norm_nonneg w
  have H0 : 0 ≤ ‖H‖ := norm_nonneg H
  refine max_le ?_ ?_
  · change ‖w.2‖ ≤ _
    nlinarith [mul_nonneg hγ n0, mul_nonneg H0 n0]
  · change ‖-(γ • w.2) - H w.1‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ]
    have p := (H.le_opNorm w.1).trans (mul_le_mul_of_nonneg_left w1 H0)
    nlinarith [mul_le_mul_of_nonneg_left w2 hγ]

/-! ### The energy of a positive definite target -/

section definite

variable (a0 : 0 < a) (a1 : a ≤ 1) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (δ0 : 0 ≤ δ) (δa : δ ≤ a)

include a1 coer δ0 δa in
theorem cross_le (w : E × E) : |δ * ⟪w.1, w.2⟫| ≤ 1 / 2 * (⟪H w.1, w.1⟫ + ‖w.2‖ ^ 2) := by
  have c := coer w.1
  have d2 : δ ^ 2 ≤ a := by nlinarith
  rw [abs_mul, abs_of_nonneg δ0]
  have t : δ * |⟪w.1, w.2⟫| ≤ δ * (‖w.1‖ * ‖w.2‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w.1 w.2) δ0
  nlinarith [sq_nonneg (δ * ‖w.1‖ - ‖w.2‖), mul_le_mul_of_nonneg_right d2 (sq_nonneg ‖w.1‖)]

include a0 a1 coer δ0 δa in
theorem energy_low (w : E × E) : a / 2 * ‖w‖ ^ 2 ≤ energy H δ w := by
  have cr := abs_le.mp (cross_le a1 coer δ0 δa w)
  have c := coer w.1
  have p := mul_le_mul_of_nonneg_left (prod_norm_sq w) a0.le
  have q := mul_le_mul_of_nonneg_right a1 (sq_nonneg ‖w.2‖)
  unfold energy
  linarith [cr.1]

include a0 a1 coer δ0 δa in
/-- **The dynamics lowers the energy** at the rate `δ / 3`. -/
theorem energy_decay (hγ : 0 ≤ γ) (δγ : δ * (2 * a + γ ^ 2) ≤ 2 * a * γ) (w : E × E) :
    2 * pairing H δ w (flow H γ w) ≤ -(δ / 3 * energy H δ w) := by
  have cr := (abs_le.mp (cross_le a1 coer δ0 δa w)).2
  have c := coer w.1
  have i := (abs_le.mp (abs_real_inner_le_norm w.1 w.2)).1
  have e : 2 * pairing H δ w (flow H γ w) = -((2 * γ - δ) * ‖w.2‖ ^ 2) - δ * γ * ⟪w.1, w.2⟫ - δ * ⟪H w.1, w.1⟫ := by
    simp only [pairing, flow, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (H w.1) w.2, real_inner_comm (H w.1) w.1]; ring
  have en : energy H δ w = ⟪H w.1, w.1⟫ + ‖w.2‖ ^ 2 + δ * ⟪w.1, w.2⟫ := rfl
  have le : δ ≤ γ := by
    have : 2 * a * δ ≤ 2 * a * γ := by nlinarith [mul_nonneg δ0 (sq_nonneg γ)]
    exact le_of_mul_le_mul_left this (by positivity)
  have k : δ * γ * (‖w.1‖ * ‖w.2‖) ≤ δ * (⟪H w.1, w.1⟫ / 2) + (γ - δ) * ‖w.2‖ ^ 2 := by
    have : 2 * a * (δ * γ * (‖w.1‖ * ‖w.2‖)) ≤ 2 * a * (δ * (⟪H w.1, w.1⟫ / 2) + (γ - δ) * ‖w.2‖ ^ 2) := by
      nlinarith [mul_nonneg δ0 (sq_nonneg (a * ‖w.1‖ - γ * ‖w.2‖)), mul_le_mul_of_nonneg_right δγ (sq_nonneg ‖w.2‖),
        mul_le_mul_of_nonneg_left c (mul_nonneg a0.le δ0)]
    exact le_of_mul_le_mul_left this (by positivity)
  have k2 : -(δ * γ * ⟪w.1, w.2⟫) ≤ δ * γ * (‖w.1‖ * ‖w.2‖) := by nlinarith [mul_le_mul_of_nonneg_left i (mul_nonneg δ0 hγ)]
  have k3 : δ / 3 * energy H δ w ≤ δ / 2 * (⟪H w.1, w.1⟫ + ‖w.2‖ ^ 2) := by rw [en]; nlinarith [mul_le_mul_of_nonneg_left cr δ0]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg ‖w.2‖), mul_nonneg δ0 (sq_nonneg ‖w.2‖)]

include a0 a1 coer δ0 δa in
/-- **One step.** If a step moves `w` to `w + h flow w` up to a vector of length `ρ |w|`, then it lowers the energy at the rate `δ / 3` up to terms of
the order `h² + ρ`. -/
theorem energy_step (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (hγ : 0 ≤ γ) (δγ : δ * (2 * a + γ ^ 2) ≤ 2 * a * γ) {h ρ : ℝ} (h0 : 0 ≤ h) (ρ0 : 0 ≤ ρ)
    {w e : E × E} (near : ‖e - (w + h • flow H γ w)‖ ≤ ρ * ‖w‖) : energy H δ e ≤
      (1 - δ / 3 * h) * energy H δ w + (‖H‖ + 1 + δ) * (2 * ρ + 2 * ρ ^ 2 + 2 * (h * (1 + γ + ‖H‖)) ^ 2) * ‖w‖ ^ 2 := by
  obtain ⟨d, hd⟩ : ∃ d, d = e - (w + h • flow H γ w) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + γ + ‖H‖ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ‖H‖ + 1 + δ := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have fl := flow_norm_le (H := H) hγ w
  rw [← hd] at near
  rw [← hg] at fl
  have e1 : e = w + (h • flow H γ w + d) := by rw [hd]; abel
  have s : ‖h • flow H γ w + d‖ ≤ (h * g + ρ) * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left fl h0]
  have p2 : pairing H δ w d ≤ C * ρ * ‖w‖ ^ 2 := by
    refine ((le_abs_self _).trans (pairing_le δ0 w d)).trans ?_
    rw [← hC]
    calc C * (‖w‖ * ‖d‖) ≤ C * (‖w‖ * (ρ * ‖w‖)) := by gcongr
      _ = _ := by ring
  have p3 : energy H δ (h • flow H γ w + d) ≤ C * (2 * (h * g) ^ 2 + 2 * ρ ^ 2) * ‖w‖ ^ 2 := by
    refine (energy_le δ0 _).trans ?_
    rw [← hC]
    calc C * ‖h • flow H γ w + d‖ ^ 2 ≤ C * ((h * g + ρ) * ‖w‖) ^ 2 := by gcongr
      _ = C * (h * g + ρ) ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ C0) (sq_nonneg _)
        nlinarith [sq_nonneg (h * g - ρ)]
  have dec := mul_le_mul_of_nonneg_left (energy_decay a0 a1 coer δ0 δa hγ δγ w) h0
  rw [e1, energy_add sym, pairing_add, ← hC, ← hg]
  linarith

/-- An inequality for the energy of a sum. -/
theorem energy_young (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (V0 : ∀ w, 0 ≤ energy H δ w) {θ : ℝ} (θ0 : 0 < θ) (u w : E × E) :
    energy H δ (u + w) ≤ (1 + θ) * energy H δ u + (1 + 1 / θ) * energy H δ w := by
  have e : energy H δ (θ • u + -w) = θ ^ 2 * energy H δ u - 2 * θ * pairing H δ u w + energy H δ w := by
    rw [energy_add sym]
    simp only [energy, pairing, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, map_smul, map_neg, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have p := V0 (θ • u + -w)
  rw [e] at p
  have k : 2 * pairing H δ u w ≤ θ * energy H δ u + 1 / θ * energy H δ w := by
    have : θ * (2 * pairing H δ u w) ≤ θ * (θ * energy H δ u + 1 / θ * energy H δ w) := by
      have : θ * (θ * energy H δ u + 1 / θ * energy H δ w) = θ ^ 2 * energy H δ u + energy H δ w := by field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_left this θ0
  rw [energy_add sym]
  linarith

end definite

end RTS.OtherKicks
