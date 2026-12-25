import RTS.LargeData.AllTimes.LongLangevinOneStep
import RTS.LargeData.AllTimes.OneStepRandomParts
/-!
# The changes in one step of the ray tracer and of the reference chain (paper: `thm:long-langevin`)

The chains of `GelPrRay` in the units of `LngForm.phi`. `mU`, `mZ` and `mX` are the parts with mean zero of the changes of `u`, `Z = u - p` and `X`.
`ru_eq` is the remainder of the change of `u`: it is of the order `h (h + 1/D)`. `Stp` collects the data of one step. The next module `LngStp` shows
that a step satisfies `LngInc.Inc`.
-/
open Real
open scoped RealInnerProductSpace

namespace RTS.LngKick
open Sampler AnisoKick GelKick GelNoise GelVel GelPrKick GelPrMean GelPrVel GelPrOne GelPrStep NoisyStep LngFluc LngDrift LngInc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The friction of the refresh. -/
noncomputable def gg (D γ h c₂ : ℝ) : ℝ := (c₂ * (√(2 * γ * h) / √D)) ^ 2 * ((D - 1) / 2)

/-- The part of the kick with mean zero, compared with the reference chain. -/
noncomputable def fl (γ h c₁ : ℝ) (S u ζ : E) : E := fluc ((dd / (dd - 1) * h) • S) (bet dd (c₁ ^ 2 * γ) h) (c₁ * alp dd γ h) u ζ

/-- The part of the refresh with mean zero, compared with the reference chain. -/
noncomputable def fr (γ h c₂ : ℝ) (u₁ ξ : E) : E := flp (c₂ * (√(2 * γ * h) / √dd)) (c₂ * alp dd γ h) u₁ ξ

/-- The part with mean zero of the change of the direction `u`. -/
noncomputable def mU (γ h c₁ c₂ : ℝ) (S u u₁ ζ ξ : E) : E :=
  (1 - gg dd γ h c₂) • (fl γ h c₁ S u ζ + (c₁ * alp dd γ h) • ζ) + (fr γ h c₂ u₁ ξ + (c₂ * alp dd γ h) • ξ)

/-- The part with mean zero of the change of `Z = u - p`. -/
noncomputable def mZ (γ h c₁ c₂ : ℝ) (S u u₁ ζ ξ : E) : E :=
  (1 - gg dd γ h c₂) • fl γ h c₁ S u ζ - (gg dd γ h c₂ * (c₁ * alp dd γ h)) • ζ + fr γ h c₂ u₁ ξ

/-- The part with mean zero of the change of the positions. -/
noncomputable def mX (γ h c₂ : ℝ) (u₁ ξ : E) : E := -((h / 2) • (fr γ h c₂ u₁ ξ + (c₂ * alp dd γ h) • ξ))

/-- **The data of one step** in units of `√D`: the state `X, u` of the ray tracer relative to the reference chain, the state `p` of the reference
chain, the scores `S` and `T`, the direction `u₁` after the kick and `u₂` after the refresh, and the new state `p'` of the reference chain. -/
structure Stp (γ h Λ c₁ c₂ B : ℝ) (p S T x ζ ξ : E) (u u₁ u₂ : Dir E) (p' dX : E) : Prop where
  D2 : 2 ≤ dd
  g0 : 0 ≤ γ
  gL : γ ≤ Λ
  L1 : 1 ≤ Λ
  LB : Λ ≤ B
  h0 : 0 ≤ h
  h1 : h ≤ 1
  hc : 0 ≤ c₁
  hs : c₁ ^ 2 + c₂ ^ 2 = 1
  hu1 : u₁ = KK ((dd / (dd - 1) * h) • S + bet dd (c₁ ^ 2 * γ) h • ζ) u
  hu2 : u₂ = nrm u₁ ((u₁ : E) + (c₂ * (√(2 * γ * h) / √dd)) • ξ)
  S8 : ‖S‖ ^ 2 ≤ 8 * B
  b1 : Bd B (u : E) x ζ
  b2 : Bd B (u₁ : E) x ξ
  hp : ‖p' - (p + h • T - (γ * h) • p + alp dd γ h • (c₁ • ζ + c₂ • ξ))‖ ≤ 2 * B ^ 2 * h ^ 2
  hX : ‖dX - (h / 2) • (((u : E) + u₁) - (p + p'))‖ ≤ 2 * B ^ 2 * h ^ 2

section
variable {γ h Λ c₁ c₂ B : ℝ} {p S T x ζ ξ : E} {u u₁ u₂ : Dir E} {p' dX : E}

theorem Stp.B1 (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) : 1 ≤ B := s.L1.trans s.LB

/-- The direction after the kick. -/
theorem kick_eq (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) : ∃ r : E, ‖r‖ ≤ 10 ^ 6 * (h ^ 2 * B ^ 4) ∧
    (u₁ : E) = u + fl γ h c₁ S u ζ + (c₁ * alp dd γ h) • ζ + (dd / (dd - 1) * h) • proj (u : E) S - (dd / (dd - 1) * (c₁ ^ 2 * γ * h)) • (u : E) + r := by
  obtain ⟨⟨-, n0, -⟩, -⟩ := parts s.g0 s.gL s.hs
  have c := change (α := c₁ * alp dd γ h) (bet_half s.D2 n0 s.h0) rfl (u : E) 0 S 0 ζ (u₁ : E) ((c₁ * alp dd γ h) • ζ)
  have b := rem_kick (u := u) s.D2 s.g0 s.gL s.L1 s.LB s.h0 s.h1 s.hs s.b1.z s.S8
  rw [← s.hu1] at b
  refine ⟨_, b, ?_⟩
  rw [fl, show proj (u : E) S = S - ⟪(u : E), S⟫ • (u : E) from rfl]
  linear_combination (norm := module) c

/-- The direction after the refresh. -/
theorem ref_eq (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) : ∃ r : E, ‖r‖ ≤ 10 ^ 4 * (h ^ 2 * B ^ 4) ∧
    (u₂ : E) = (1 - gg dd γ h c₂) • (u₁ : E) + (c₂ * alp dd γ h) • ξ + fr γ h c₂ (u₁ : E) ξ + r := by
  have c := pr_change (c₂ * (√(2 * γ * h) / √dd)) (c₂ * alp dd γ h) (u₁ : E) 0 ξ (u₂ : E)
  have b := rem_ref (u₁ := u₁) s.D2 s.g0 s.gL s.L1 s.LB s.h0 s.hs rfl s.b2.z
  rw [← s.hu2] at b
  refine ⟨_, b, ?_⟩
  rw [fr, gg]
  linear_combination (norm := module) c

/-- **The remainder of the change of the direction.** -/
theorem ru_eq (s : Stp γ h Λ c₁ c₂ B p S T x ζ ξ u u₁ u₂ p' dX) : ∃ r : E, ‖r‖ ≤ 10 ^ 7 * (h * (h + 1 / dd) * B ^ 5) ∧
    ((u₂ : E) - u) = h • dirV γ (u : E) S + mU γ h c₁ c₂ S (u : E) (u₁ : E) ζ ξ + r := by
  obtain ⟨r₁, h₁, e₁⟩ := kick_eq s
  obtain ⟨r₂, h₂, e₂⟩ := ref_eq s
  have D0 : 0 < dd := by linarith [s.D2]
  have B1 := s.B1
  have B0 : 0 ≤ B := by linarith
  have h0 := s.h0
  have h1 := s.h1
  obtain ⟨⟨c1, n0, nL⟩, ⟨c2, m0, mL⟩⟩ := parts s.g0 s.gL s.hs
  obtain ⟨k1, k2, k3⟩ := kap s.D2
  obtain ⟨ge, gp, gl⟩ := fric s.D2 s.g0 s.gL h0 s.hs (g := gg dd γ h c₂) rfl
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = dd / (dd - 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = gg dd γ h c₂ := ⟨_, rfl⟩
  rw [← hκ] at k1 k2 k3 e₁
  rw [← hg] at ge gp gl e₂
  have gB : g ≤ B * h := gl.trans (by gcongr; exact s.LB)
  have i0 : 0 ≤ 1 / dd := by positivity
  refine ⟨(((1 - g) * κ - 1) * h) • proj (u : E) S + (γ * h - g - (1 - g) * κ * (c₁ ^ 2 * γ * h)) • (u : E) + (1 - g) • r₁ + r₂, ?_, ?_⟩
  · have a1 : |(1 - g) * κ - 1| ≤ 2 * B * (h + 1 / dd) := by
      have : 2 / dd = 2 * (1 / dd) := by ring
      have q0 : 0 ≤ g * κ := by positivity
      have q1 : g * κ ≤ B * h * 2 := by gcongr
      have q2 : 1 / dd ≤ B * (1 / dd) := le_mul_of_one_le_left i0 B1
      rw [abs_le]; constructor <;> nlinarith
    have a2 : |γ * h - g - (1 - g) * κ * (c₁ ^ 2 * γ * h)| ≤ 5 * B ^ 2 * (h * (h + 1 / dd)) := by
      obtain ⟨a, ha⟩ : ∃ a, a = c₁ ^ 2 * γ * h := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = c₂ ^ 2 * γ * h := ⟨_, rfl⟩
      have ab : γ * h = a + b := by rw [ha, hb]; linear_combination (-(γ * h)) * s.hs
      have a0 : 0 ≤ a := by rw [ha]; positivity
      have b0 : 0 ≤ b := by rw [hb]; positivity
      have aB : a ≤ B * h := by rw [ha]; exact (mul_le_mul_of_nonneg_right nL h0).trans (by gcongr; exact s.LB)
      have bB : b ≤ B * h := by rw [hb]; exact (mul_le_mul_of_nonneg_right mL h0).trans (by gcongr; exact s.LB)
      have e : γ * h - g - (1 - g) * κ * a = b * (1 / dd) - (κ - 1) * a + g * κ * a := by rw [ab, ge, ← hb]; ring
      have t1 : b * (1 / dd) ≤ B * h * (1 / dd) := by gcongr
      have t2 : (κ - 1) * a ≤ 2 / dd * (B * h) := by gcongr
      have t3 : g * κ * a ≤ B * h * 2 * (B * h) := by gcongr
      have t4 : 0 ≤ (κ - 1) * a := mul_nonneg (by linarith) a0
      have t5 : 0 ≤ b * (1 / dd) := by positivity
      have t6 : 0 ≤ g * κ * a := by positivity
      have t7 : 2 / dd * (B * h) = 2 * (B * h * (1 / dd)) := by ring
      have BB : B * h * (1 / dd) ≤ B ^ 2 * h * (1 / dd) := by gcongr; nlinarith
      have t8 : 0 ≤ B * h * (1 / dd) := by positivity
      have t9 : 0 ≤ B ^ 2 * h * h := by positivity
      rw [← ha, e, abs_le]; constructor <;> nlinarith
    have a3 : |1 - g| ≤ 2 * B := by
      have : B * h ≤ B * 1 := by gcongr
      rw [abs_le]; constructor <;> linarith
    have S3 : ‖proj (u : E) S‖ ≤ 3 * B := by
      refine (norm_proj_le (norm_dir u) S).trans (le_of_sq_le_sq (s.S8.trans ?_) (by positivity))
      nlinarith
    have x1 : ‖(((1 - g) * κ - 1) * h) • proj (u : E) S‖ ≤ 6 * (h * (h + 1 / dd) * B ^ 2) := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
      calc _ ≤ 2 * B * (h + 1 / dd) * h * (3 * B) := by gcongr
        _ = _ := by ring
    have x2 : ‖(γ * h - g - (1 - g) * κ * (c₁ ^ 2 * γ * h)) • (u : E)‖ ≤ 5 * (h * (h + 1 / dd) * B ^ 2) := by
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]; exact a2.trans (le_of_eq (by ring))
    have x3 : ‖(1 - g) • r₁‖ ≤ 2 * 10 ^ 6 * (h * h * B ^ 5) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ 2 * B * (10 ^ 6 * (h ^ 2 * B ^ 4)) := by gcongr
        _ = _ := by ring
    have hh : h * h * B ^ 5 ≤ h * (h + 1 / dd) * B ^ 5 := by gcongr; linarith
    have pw : ∀ {j : ℕ}, j ≤ 5 → h * (h + 1 / dd) * B ^ j ≤ h * (h + 1 / dd) * B ^ 5 := fun hj =>
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 hj) (by positivity)
    have y1 := pw (show 2 ≤ 5 by norm_num)
    have x4 : ‖r₂‖ ≤ 10 ^ 4 * (h * (h + 1 / dd) * B ^ 5) := h₂.trans (by
      have : h ^ 2 * B ^ 4 ≤ h * h * B ^ 5 := by rw [sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 (by norm_num)) (by positivity)
      linarith)
    have y0 : 0 ≤ h * (h + 1 / dd) * B ^ 5 := by positivity
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
    linarith
  · rw [show proj (u : E) S = S - ⟪(u : E), S⟫ • (u : E) from rfl] at e₁ ⊢
    rw [mU, dirV, ← hg]
    linear_combination (norm := module) (1 - g) • e₁ + e₂

end

end RTS.LngKick
