import RTS.Bias.EveryLength.AlmostLinearMaps
import RTS.Bias.RandomLength.NoisyNearClean

/-!
# Two trajectories near a flow (paper: `thm:every-length`, common part)

The end of two trajectories is a function of the two directions. If this function is almost linear and invertible along a family of directions for the map `φ` and the start `x₀`, then
the same holds for all maps close to `φ` with bounded second differences, for all starts near `x₀` and for directions near the family (`near_pair`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasPair

open Sampler NoisyStep ZigSec ZigNoise ClasSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The end of two trajectories whose directions are the normalized vectors `e₁ + w₁ + P₁ a` and `e₂ + w₂ + P₂ a`. -/
noncomputable def Gm (F₁ F₂ : Phase E → Phase E) (e₁ e₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (x w₁ w₂ a : E) : E :=
  (F₂ ((F₁ (x, nrm e₁ (e₁ + (w₁ + P₁ a)))).1, nrm e₂ (e₂ + (w₂ + P₂ a)))).1

/-- **Full rank at `x₀`.** The end of two trajectories of `φ` is close to the invertible linear map `Λ` along the family `(P₁ a, P₂ a)`. -/
structure Full (φ : Phase E → Phase E) (x₀ : E) (e₁ e₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (Λ : E ≃L[ℝ] E) (ρ κ : ℝ) : Prop where
  ρ0 : 0 < ρ
  κ0 : 0 ≤ κ
  κ1 : κ * ‖(Λ.symm : E →L[ℝ] E)‖ < 1
  lin : ∀ a, ‖a‖ ≤ ρ → ∀ a', ‖a'‖ ≤ ρ → ‖Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a - Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a' - Λ (a - a')‖ ≤ κ * ‖a - a'‖

theorem Ph_two {lm : ℝ} (l0 : 0 ≤ lm) (y₀ y₁ y₂ : E) (n₀ n₁ n₂ : Dir E) :
    Ph lm (y₀, n₀) (y₁, n₁) (y₂, n₂) ≤ 2 * Qd lm y₀ y₁ y₂ + 2 * Qd lm (n₀ : E) n₁ n₂ := by
  have sq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b)]
  have h1 := sq2 ‖y₂ - y₀‖ ‖(n₂ : E) - n₀‖
  have h2 := mul_le_mul_of_nonneg_left (sq2 ‖y₁ - y₀‖ ‖(n₁ : E) - n₀‖) l0
  have h3 := norm_nonneg (dd lm y₀ y₁ y₂)
  have h4 := norm_nonneg (dd lm (n₀ : E) n₁ n₂)
  simp only [Ph, Qd]
  linarith

theorem Qd_fst {lm : ℝ} (l0 : 0 ≤ lm) (z₀ z₁ z₂ : Phase E) : Qd lm z₀.1 z₁.1 z₂.1 ≤ Ph lm z₀ z₁ z₂ := by
  have h1 : ‖z₂.1 - z₀.1‖ ^ 2 ≤ (‖z₂.1 - z₀.1‖ + ‖(z₂.2 : E) - z₀.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) 2
  have h2 : ‖z₁.1 - z₀.1‖ ^ 2 ≤ (‖z₁.1 - z₀.1‖ + ‖(z₁.2 : E) - z₀.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) 2
  have h2 := mul_le_mul_of_nonneg_left h2 l0
  have h3 := norm_nonneg (dd lm (z₀.2 : E) z₁.2 z₂.2)
  simp only [Ph, Qd]
  linarith

theorem Qd_const (lm : ℝ) (x : E) : Qd lm x x x = 0 := by simp [Qd, dd]

/-- The bounds of `nrm_dd` as one property of a constant. -/
structure Nb (e : Dir E) (C : ℝ) : Prop where
  c0 : 0 ≤ C
  lip : ∀ v v' : E, ‖v‖ ≤ 1 / 2 → ‖v'‖ ≤ 1 / 2 → ‖(nrm e (e + v) : E) - nrm e (e + v')‖ ≤ C * ‖v - v'‖
  sd : ∀ lm : ℝ, 0 ≤ lm → ∀ v₀ v₁ v₂ : E, ‖v₀‖ ≤ 1 / 2 → ‖v₁‖ ≤ 1 / 2 → ‖v₂‖ ≤ 1 / 2 →
      ‖dd lm (nrm e (e + v₀) : E) (nrm e (e + v₁)) (nrm e (e + v₂))‖ ≤ C * Qd lm v₀ v₁ v₂

theorem Qd_nrm {e : Dir E} {C : ℝ} (H : Nb e C) {lm : ℝ} (l0 : 0 ≤ lm) {v₀ v₁ v₂ : E} (h0 : ‖v₀‖ ≤ 1 / 2) (h1 : ‖v₁‖ ≤ 1 / 2) (h2 : ‖v₂‖ ≤ 1 / 2) :
    Qd lm (nrm e (e + v₀) : E) (nrm e (e + v₁)) (nrm e (e + v₂)) ≤ (C + C ^ 2) * Qd lm v₀ v₁ v₂ := by
  have c0 := H.c0
  have b0 := H.sd lm l0 v₀ v₁ v₂ h0 h1 h2
  have b1 := pow_le_pow_left₀ (norm_nonneg _) (H.lip v₂ v₀ h2 h0) 2
  have b2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (H.lip v₁ v₀ h1 h0) 2) l0
  have q := norm_nonneg (dd lm v₀ v₁ v₂)
  have q' : 0 ≤ C ^ 2 * ‖dd lm v₀ v₁ v₂‖ := by positivity
  have e : (C + C ^ 2) * Qd lm v₀ v₁ v₂ = C * Qd lm v₀ v₁ v₂ + (C ^ 2 * ‖dd lm v₀ v₁ v₂‖ + ((C * ‖v₂ - v₀‖) ^ 2 + lm * (C * ‖v₁ - v₀‖) ^ 2)) := by simp only [Qd]; ring
  rw [e]
  conv_lhs => rw [Qd]
  linarith

/-- The constant of the second differences. -/
noncomputable def Hc (C C₁ C₂ : ℝ) (P₁ P₂ : E →L[ℝ] E) : ℝ :=
  C * (2 * (C * (2 * ((C₁ + C₁ ^ 2) * (‖P₁‖ + ‖P₁‖ ^ 2)))) + 2 * ((C₂ + C₂ ^ 2) * (‖P₂‖ + ‖P₂‖ ^ 2)))

/-- Second differences of the end of two trajectories. -/
theorem dd_Gm {F₁ F₂ : Phase E → Phase E} {R C C₁ C₂ : ℝ} (C0 : 0 ≤ C) (h1 : Reg F₁ R C) (h2 : Reg F₂ R C) {e₁ e₂ : Dir E} (N₁ : Nb e₁ C₁) (N₂ : Nb e₂ C₂)
    (P₁ P₂ : E →L[ℝ] E) {x w₁ w₂ : E} (hx : ‖x‖ ≤ R) (hy : ∀ u, ‖(F₁ (x, u)).1‖ ≤ R) {lm : ℝ} (l0 : 0 ≤ lm) {a₀ a₁ a₂ : E}
    (g0 : ‖w₁ + P₁ a₀‖ ≤ 1 / 2 ∧ ‖w₂ + P₂ a₀‖ ≤ 1 / 2) (g1 : ‖w₁ + P₁ a₁‖ ≤ 1 / 2 ∧ ‖w₂ + P₂ a₁‖ ≤ 1 / 2) (g2 : ‖w₁ + P₁ a₂‖ ≤ 1 / 2 ∧ ‖w₂ + P₂ a₂‖ ≤ 1 / 2) :
    ‖dd lm (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₀) (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₁) (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₂)‖ ≤ Hc C C₁ C₂ P₁ P₂ * Qd lm a₀ a₁ a₂ := by
  have c1 := N₁.c0
  have c2 := N₂.c0
  obtain ⟨z, hz⟩ : ∃ z : E → Phase E, z = fun a => (x, nrm e₁ (e₁ + (w₁ + P₁ a))) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : E → Dir E, n = fun a => nrm e₂ (e₂ + (w₂ + P₂ a)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qd lm a₀ a₁ a₂ := ⟨_, rfl⟩
  have b1 : Ph lm (z a₀) (z a₁) (z a₂) ≤ 2 * ((C₁ + C₁ ^ 2) * (‖P₁‖ + ‖P₁‖ ^ 2)) * Q := by
    rw [hz]
    refine (Ph_two l0 x x x _ _ _).trans ?_
    rw [Qd_const, mul_zero, zero_add, mul_assoc, mul_assoc, hQ]
    exact mul_le_mul_of_nonneg_left ((Qd_nrm N₁ l0 g0.1 g1.1 g2.1).trans (mul_le_mul_of_nonneg_left (Qd_lin P₁ w₁ l0 a₀ a₁ a₂) (by positivity))) zero_le_two
  have b2 : Qd lm (F₁ (z a₀)).1 (F₁ (z a₁)).1 (F₁ (z a₂)).1 ≤ C * (2 * ((C₁ + C₁ ^ 2) * (‖P₁‖ + ‖P₁‖ ^ 2)) * Q) :=
    (Qd_fst l0 _ _ _).trans ((h1.sd lm l0 _ _ _ (by rw [hz]; exact hx) (by rw [hz]; exact hx) (by rw [hz]; exact hx)).trans (mul_le_mul_of_nonneg_left b1 C0))
  have b3 : Qd lm (n a₀ : E) (n a₁) (n a₂) ≤ (C₂ + C₂ ^ 2) * (‖P₂‖ + ‖P₂‖ ^ 2) * Q := by
    rw [hn, mul_assoc, hQ]
    exact (Qd_nrm N₂ l0 g0.2 g1.2 g2.2).trans (mul_le_mul_of_nonneg_left (Qd_lin P₂ w₂ l0 a₀ a₁ a₂) (by positivity))
  have b4 := Ph_two l0 (F₁ (z a₀)).1 (F₁ (z a₁)).1 (F₁ (z a₂)).1 (n a₀) (n a₁) (n a₂)
  have hz1 : ∀ a, ‖(F₁ (z a)).1‖ ≤ R := fun a => by rw [hz]; exact hy _
  have b5 := h2.sd lm l0 ((F₁ (z a₀)).1, n a₀) ((F₁ (z a₁)).1, n a₁) ((F₁ (z a₂)).1, n a₂) (hz1 a₀) (hz1 a₁) (hz1 a₂)
  have b6 : ‖dd lm (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₀) (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₁) (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₂)‖ ≤
      Ph lm (F₂ ((F₁ (z a₀)).1, n a₀)) (F₂ ((F₁ (z a₁)).1, n a₁)) (F₂ ((F₁ (z a₂)).1, n a₂)) := by
    have := Qd_fst l0 (F₂ ((F₁ (z a₀)).1, n a₀)) (F₂ ((F₁ (z a₁)).1, n a₁)) (F₂ ((F₁ (z a₂)).1, n a₂))
    refine le_trans ?_ this
    rw [hz, hn, Qd]
    exact le_add_of_nonneg_right (by positivity)
  refine b6.trans (b5.trans ?_)
  have b7 := mul_le_mul_of_nonneg_left (b4.trans (add_le_add (mul_le_mul_of_nonneg_left b2 zero_le_two) (mul_le_mul_of_nonneg_left b3 zero_le_two))) C0
  refine b7.trans (le_of_eq ?_)
  rw [Hc, ← hQ]; ring

/-- The distance of the ends for two maps, two starts and two shifts of the directions. -/
theorem dist_Gm {φ F₁ F₂ : Phase E → Phase E} {R C C₁ C₂ δ : ℝ} (C0 : 0 ≤ C) (hφ : Reg φ R C) {e₁ e₂ : Dir E} (N₁ : Nb e₁ C₁) (N₂ : Nb e₂ C₂)
    (n1 : ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(F₁ z).1 - (φ z).1‖ ≤ δ) (n2 : ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(F₂ z).1 - (φ z).1‖ ≤ δ)
    (P₁ P₂ : E →L[ℝ] E) {x x₀ w₁ w₂ a : E} (hx : ‖x‖ ≤ R) (hx₀ : ‖x₀‖ ≤ R) (hy : ∀ u, ‖(F₁ (x, u)).1‖ ≤ R) (hy₀ : ∀ u, ‖(φ (x₀, u)).1‖ ≤ R)
    (d0 : ‖x - x₀‖ ≤ δ) (d1 : ‖w₁‖ ≤ δ) (d2 : ‖w₂‖ ≤ δ)
    (g0 : ‖w₁ + P₁ a‖ ≤ 1 / 2 ∧ ‖w₂ + P₂ a‖ ≤ 1 / 2) (g1 : ‖(0 : E) + P₁ a‖ ≤ 1 / 2 ∧ ‖(0 : E) + P₂ a‖ ≤ 1 / 2) :
    ‖Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a - Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a‖ ≤ (1 + C * (1 + C * (1 + C₁) + C₂)) * δ := by
  have c1 := N₁.c0
  have c2 := N₂.c0
  obtain ⟨u, hu⟩ : ∃ u, u = nrm e₁ (e₁ + (w₁ + P₁ a)) := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u, u = nrm e₁ (e₁ + (0 + P₁ a)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ u, u = nrm e₂ (e₂ + (w₂ + P₂ a)) := ⟨_, rfl⟩
  obtain ⟨v₀, hv₀⟩ : ∃ u, u = nrm e₂ (e₂ + (0 + P₂ a)) := ⟨_, rfl⟩
  have a1 : ‖(u : E) - u₀‖ ≤ C₁ * δ := by
    rw [hu, hu₀]
    refine (N₁.lip _ _ g0.1 g1.1).trans (mul_le_mul_of_nonneg_left ?_ c1)
    rwa [show w₁ + P₁ a - (0 + P₁ a) = w₁ by abel]
  have a2 : ‖(v : E) - v₀‖ ≤ C₂ * δ := by
    rw [hv, hv₀]
    refine (N₂.lip _ _ g0.2 g1.2).trans (mul_le_mul_of_nonneg_left ?_ c2)
    rwa [show w₂ + P₂ a - (0 + P₂ a) = w₂ by abel]
  have l1 := hφ.lip (x, u) (x₀, u₀) hx hx₀
  simp only at l1
  have b1 : ‖(φ (x, u)).1 - (φ (x₀, u₀)).1‖ ≤ C * (δ + C₁ * δ) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (l1.trans (mul_le_mul_of_nonneg_left (add_le_add d0 a1) C0))
  have b2 : ‖(F₁ (x, u)).1 - (φ (x₀, u₀)).1‖ ≤ δ + C * (δ + C₁ * δ) := by
    have e : (F₁ (x, u)).1 - (φ (x₀, u₀)).1 = ((F₁ (x, u)).1 - (φ (x, u)).1) + ((φ (x, u)).1 - (φ (x₀, u₀)).1) := by abel
    rw [e]; exact (norm_add_le _ _).trans (add_le_add (n1 (x, u) hx) b1)
  have l2 := hφ.lip ((F₁ (x, u)).1, v) ((φ (x₀, u₀)).1, v₀) (hy u) (hy₀ u₀)
  simp only at l2
  have b3 : ‖(φ ((F₁ (x, u)).1, v)).1 - (φ ((φ (x₀, u₀)).1, v₀)).1‖ ≤ C * (δ + C * (δ + C₁ * δ) + C₂ * δ) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (l2.trans (mul_le_mul_of_nonneg_left (add_le_add b2 a2) C0))
  have b4 := n2 ((F₁ (x, u)).1, v) (hy u)
  have e : Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a - Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a =
      ((F₂ ((F₁ (x, u)).1, v)).1 - (φ ((F₁ (x, u)).1, v)).1) + ((φ ((F₁ (x, u)).1, v)).1 - (φ ((φ (x₀, u₀)).1, v₀)).1) := by
    rw [hu, hu₀, hv, hv₀]; simp only [Gm]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add b4 b3).trans (le_of_eq (by ring)))

/-- **Full rank survives small changes** of the maps, of the start and of the directions. -/
theorem near_pair [Nontrivial E] {φ : Phase E → Phase E} {R C S : ℝ} (C0 : 0 ≤ C) (hφ : Reg φ R C) (S0 : 0 ≤ S) (path : ∀ z, ‖(φ z).1 - z.1‖ ≤ S) {x₀ : E}
    (hR : ‖x₀‖ + S + 2 ≤ R) {e₁ e₂ : Dir E} {C₁ C₂ : ℝ} (N₁ : Nb e₁ C₁) (N₂ : Nb e₂ C₂) {P₁ P₂ : E →L[ℝ] E} {Λ : E ≃L[ℝ] E} {ρ κ : ℝ} (H : Full φ x₀ e₁ e₂ P₁ P₂ Λ ρ κ) :
    ∃ r δ κ' : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 ≤ κ' ∧ κ' < ‖(Λ.symm : E →L[ℝ] E)‖⁻¹ ∧ (∀ a, ‖a‖ ≤ r → ‖P₁ a‖ ≤ 1 / 4 ∧ ‖P₂ a‖ ≤ 1 / 4) ∧
      ∀ F₁ F₂ : Phase E → Phase E, Reg F₁ R C → Reg F₂ R C → (∀ z : Phase E, ‖z.1‖ ≤ R → ‖(F₁ z).1 - (φ z).1‖ ≤ δ) →
        (∀ z : Phase E, ‖z.1‖ ≤ R → ‖(F₂ z).1 - (φ z).1‖ ≤ δ) → ∀ x w₁ w₂ : E, ‖x - x₀‖ ≤ δ → ‖w₁‖ ≤ δ → ‖w₂‖ ≤ δ →
          (∀ a, ‖a‖ ≤ r → ∀ a', ‖a'‖ ≤ r →
            ‖Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a - Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a' - Λ (a - a')‖ ≤ κ' * ‖a - a'‖) ∧
          ‖Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ 0 - Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 0‖ ≤ (‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ') * r / 2 := by
  have c1 := N₁.c0
  have c2 := N₂.c0
  have ρ0 := H.ρ0
  have κ0 := H.κ0
  obtain ⟨n, hn⟩ : ∃ n, n = ‖(Λ.symm : E →L[ℝ] E)‖ := ⟨_, rfl⟩
  have n0 : 0 < n := by
    rw [hn]
    refine norm_pos_iff.mpr fun h => ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have : Λ.symm v = 0 := by have := congrArg (fun f : E →L[ℝ] E => f v) h; simpa using this
    exact hv (by simpa using this)
  have κn : κ < n⁻¹ := by rw [← one_div, lt_div_iff₀ n0, hn]; exact H.κ1
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = (κ + n⁻¹) / 2 := ⟨_, rfl⟩
  have k1 : κ < κ' := by rw [hκ']; linarith
  have k2 : κ' < n⁻¹ := by rw [hκ']; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = 1 + ‖P₁‖ + ‖P₂‖ := ⟨_, rfl⟩
  have q1 := norm_nonneg P₁
  have q2 := norm_nonneg P₂
  have p0 : 0 < p := by rw [hp]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = min (ρ / 2) (1 / (8 * p)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : 2 * r ≤ ρ := by have : r ≤ ρ / 2 := by rw [hr]; exact min_le_left _ _
                            linarith
  have r2 : p * (2 * r) ≤ 1 / 4 := by
    have : r ≤ 1 / (8 * p) := by rw [hr]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hP : ∀ a, ‖a‖ ≤ 2 * r → ‖P₁ a‖ ≤ 1 / 4 ∧ ‖P₂ a‖ ≤ 1 / 4 := fun a ha =>
    ⟨(P₁.le_opNorm a).trans ((mul_le_mul (by rw [hp]; linarith) ha (norm_nonneg _) p0.le).trans r2),
      (P₂.le_opNorm a).trans ((mul_le_mul (by rw [hp]; linarith) ha (norm_nonneg _) p0.le).trans r2)⟩
  obtain ⟨HH, hHH⟩ : ∃ HH, HH = Hc C C₁ C₂ P₁ P₂ := ⟨_, rfl⟩
  have HH0 : 0 ≤ HH := by rw [hHH, Hc]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (n⁻¹ - κ') * r / 2 := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; have : 0 < n⁻¹ - κ' := by linarith
                        positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min r 1) (min ((κ' - κ) / (2 + 2 * (2 * HH))) s) := ⟨_, rfl⟩
  have kk : 0 < κ' - κ := by linarith
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ r := by rw [hε]; exact (min_le_left _ _).trans (min_le_left _ _)
  have ε2 : ε ≤ 1 := by rw [hε]; exact (min_le_left _ _).trans (min_le_right _ _)
  have ε3 : (2 + 2 * (2 * HH)) * ε ≤ κ' - κ := by
    have : ε ≤ (κ' - κ) / (2 + 2 * (2 * HH)) := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have ε4 : ε ≤ s := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  have εs : ε ^ 2 ≤ ε := by nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + C * (1 + C * (1 + C₁) + C₂) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 4) (ε ^ 2 / M) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 / 4 := by rw [hδ]; exact min_le_left _ _
  have δ2 : M * δ ≤ ε ^ 2 := by
    have : δ ≤ ε ^ 2 / M := by rw [hδ]; exact min_le_right _ _
    rwa [le_div_iff₀ M0, mul_comm] at this
  rw [← hn]
  refine ⟨r, δ, κ', r0, δ0, δ1, by linarith, k2, fun a ha => hP a (by linarith), fun F₁ F₂ R₁ R₂ n1 n2 x w₁ w₂ d0 d1 d2 => ?_⟩
  have hx₀ : ‖x₀‖ ≤ R := by linarith
  have hx1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have := norm_add_le (x - x₀) x₀
    rw [sub_add_cancel] at this; linarith
  have hx : ‖x‖ ≤ R := by linarith
  have pφ : ∀ (y : E) (u : Dir E), ‖(φ (y, u)).1‖ ≤ ‖y‖ + S := fun y u => by
    have := norm_add_le ((φ (y, u)).1 - y) y
    rw [sub_add_cancel] at this; have := path (y, u); linarith
  have hy₀ : ∀ u, ‖(φ (x₀, u)).1‖ ≤ R := fun u => (pφ x₀ u).trans (by linarith)
  have hy : ∀ u, ‖(F₁ (x, u)).1‖ ≤ R := fun u => by
    have h1 := norm_add_le ((F₁ (x, u)).1 - (φ (x, u)).1) (φ (x, u)).1
    rw [sub_add_cancel] at h1
    linarith [n1 (x, u) hx, pφ x u]
  have half : ∀ (w v : E), ‖w‖ ≤ δ → ‖v‖ ≤ 1 / 4 → ‖w + v‖ ≤ 1 / 2 := fun w v hw hv => (norm_add_le _ _).trans (by linarith)
  have hg : ∀ a, ‖a‖ ≤ 2 * r → (‖w₁ + P₁ a‖ ≤ 1 / 2 ∧ ‖w₂ + P₂ a‖ ≤ 1 / 2) ∧ (‖(0 : E) + P₁ a‖ ≤ 1 / 2 ∧ ‖(0 : E) + P₂ a‖ ≤ 1 / 2) := fun a ha =>
    ⟨⟨half _ _ d1 (hP a ha).1, half _ _ d2 (hP a ha).2⟩, half _ _ (by rw [norm_zero]; exact δ0.le) (hP a ha).1, half _ _ (by rw [norm_zero]; exact δ0.le) (hP a ha).2⟩
  obtain ⟨A, hA⟩ : ∃ A : E → E, A = fun a => Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a - Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a := ⟨_, rfl⟩
  have A0 : ∀ a, ‖a‖ ≤ 2 * r → ‖A a‖ ≤ ε ^ 2 := fun a ha => by
    rw [hA]
    refine (dist_Gm C0 hφ N₁ N₂ n1 n2 P₁ P₂ hx hx₀ hy hy₀ d0 d1 d2 (hg a ha).1 (hg a ha).2).trans ?_
    rw [← hM]; exact δ2
  have A2 : ∀ lm : ℝ, 0 ≤ lm → ∀ a₀ a₁ a₂ : E, ‖a₀‖ ≤ 2 * r → ‖a₁‖ ≤ 2 * r → ‖a₂‖ ≤ 2 * r → ‖dd lm (A a₀) (A a₁) (A a₂)‖ ≤ 2 * HH * Qd lm a₀ a₁ a₂ :=
    fun lm l0 a₀ a₁ a₂ h0 h1 h2 => by
      have t1 := dd_Gm C0 R₁ R₂ N₁ N₂ P₁ P₂ hx hy l0 (hg a₀ h0).1 (hg a₁ h1).1 (hg a₂ h2).1
      have t2 := dd_Gm C0 hφ hφ N₁ N₂ P₁ P₂ hx₀ hy₀ l0 (hg a₀ h0).2 (hg a₁ h1).2 (hg a₂ h2).2
      rw [← hHH] at t1 t2
      have e : dd lm (A a₀) (A a₁) (A a₂) = dd lm (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₀) (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₁) (Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a₂) -
          dd lm (Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a₀) (Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a₁) (Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a₂) := by rw [hA]; simp only [dd]; module
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨fun a ha a' ha' => ?_, ?_⟩
  · have f := flat (by positivity : (0 : ℝ) ≤ 2 * HH) ε0 ε1 A0 A2 a' a ha' ha
    have g := H.lin a (by linarith) a' (by linarith)
    have e : Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a - Gm F₁ F₂ e₁ e₂ P₁ P₂ x w₁ w₂ a' - Λ (a - a') =
        (A a - A a') + (Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a - Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 a' - Λ (a - a')) := by simp only [hA]; abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (f.trans (mul_le_mul_of_nonneg_right ε3 (norm_nonneg _))) g).trans (le_of_eq (by ring)))
  · have := A0 0 (by rw [norm_zero]; positivity)
    rw [hA] at this
    rw [← hs]
    exact this.trans (εs.trans ε4)

end RTS.ClasPair
