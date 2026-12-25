import RTS.Accuracy.Contraction.CoupledMiniBatchStep
import RTS.Directional.MiniBatchStep.MiniBatchEnergyOneStep
import RTS.Directional.MiniBatchStep.MiniBatchChain

/-!
# An exponential moment of the energy (paper: `thm:contraction`)

`En U k h z = U (y) + k |v|²` with the midpoint `y` of the next step. The damping of the batch never raises this energy, whatever the
batch is, so its exponential moments stay finite although the damping is random. A step lowers the energy by a multiple of
`(1 - c²) |v|²` and the refresh and the noise add a bounded amount.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateEnergy

open RateForm RatePair KineticRefresh ChainStep StepLyap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} [Fintype β]

/-- `U` has the gradient `-s` and a Hessian of at most `M`, in integrated form. -/
def Smooth (U : E → ℝ) (s : E → E) (M : ℝ) : Prop := ∀ y w, U (y + w) ≤ U y - ⟪s y, w⟫ + M / 2 * ‖w‖ ^ 2

/-- The energy at the midpoint of the next step. -/
noncomputable def En (U : E → ℝ) (k h : ℝ) (z : E × E) : ℝ := U (mid h z) + k * ‖z.2‖ ^ 2

/-- The weight of the velocity in the energy. -/
noncomputable def kc (c : ℝ) : ℝ := (1 + c) / 4 * (1 + (1 - c ^ 2) / 4)

/-- One step of the chain from `z` with the batch `b` and the refresh noise `ζ`. -/
noncomputable def Fs (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h c σ : ℝ) (q : (E × E) × (β × E)) : E × E :=
  mv (mid h q.1 + (h / 2) • vk s n K h q.2.1 (mid h q.1) q.1.2, vk s n K h q.2.1 (mid h q.1) q.1.2) c σ q.2.2

theorem Fs_mid (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h c σ : ℝ) (z : E × E) (b : β) (ζ : E) :
    mid h (Fs s n K h c σ (z, (b, ζ))) =
      mid h z + ((h * (1 + c) / 2) • vk s n K h b (mid h z) z.2 + (h / 2 * σ) • ζ) := by
  simp only [Fs, mv, mid]; module

theorem Fs_vel (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h c σ : ℝ) (z : E × E) (b : β) (ζ : E) :
    (Fs s n K h c σ (z, (b, ζ))).2 = c • vk s n K h b (mid h z) z.2 + σ • ζ := rfl

theorem kc_bd {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) : 0 < kc c ∧ kc c ≤ 5 / 8 := by
  unfold kc
  have : 0 ≤ 1 - c ^ 2 := by nlinarith
  constructor
  · positivity
  · nlinarith [sq_nonneg c, mul_nonneg c0 c0]

/-- The energy after the step is a quadratic function of the refresh noise. -/
theorem quad {U : E → ℝ} {s : E → E} {M h c σ : ℝ} (hU : Smooth U s M) (y p v₁ : E) (hv : v₁ = p + h • s y) (ζ : E) (k : ℝ) :
    U (y + ((h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ)) + k * ‖c • v₁ + σ • ζ‖ ^ 2 ≤
      (U y + (1 + c) / 4 * ‖p‖ ^ 2 - (1 + c) / 4 * ‖v₁‖ ^ 2 - h ^ 2 * (1 + c) / 4 * ‖s y‖ ^ 2 +
          M * h ^ 2 * (1 + c) ^ 2 / 8 * ‖v₁‖ ^ 2 + k * c ^ 2 * ‖v₁‖ ^ 2) +
        ⟪ζ, (-(h / 2 * σ)) • s y + (σ * (M * h ^ 2 * (1 + c) / 4 + 2 * k * c)) • v₁⟫ + σ ^ 2 * (k + M * h ^ 2 / 8) * ‖ζ‖ ^ 2 := by
  have a := hU y ((h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ)
  have e1 : ‖p‖ ^ 2 = ‖v₁‖ ^ 2 - 2 * h * ⟪s y, v₁⟫ + h ^ 2 * ‖s y‖ ^ 2 := by
    have : p = v₁ - h • s y := by rw [hv]; abel
    rw [this, norm_sub_sq_real, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm]; ring
  have e2 : ‖(h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ‖ ^ 2 =
      (h * (1 + c) / 2) ^ 2 * ‖v₁‖ ^ 2 + 2 * ((h * (1 + c) / 2) * (h / 2 * σ)) * ⟪ζ, v₁⟫ + (h / 2 * σ) ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm]; ring
  have e3 : ‖c • v₁ + σ • ζ‖ ^ 2 = c ^ 2 * ‖v₁‖ ^ 2 + 2 * (c * σ) * ⟪ζ, v₁⟫ + σ ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm]; ring
  have e4 : ⟪s y, (h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ⟫ = (h * (1 + c) / 2) * ⟪s y, v₁⟫ + (h / 2 * σ) * ⟪ζ, s y⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm ζ]
  have e5 : ⟪ζ, (-(h / 2 * σ)) • s y + (σ * (M * h ^ 2 * (1 + c) / 4 + 2 * k * c)) • v₁⟫ =
      -(h / 2 * σ) * ⟪ζ, s y⟫ + σ * (M * h ^ 2 * (1 + c) / 4 + 2 * k * c) * ⟪ζ, v₁⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [e2, e4] at a
  rw [e3, e5, e1]
  linarith

/-- The terms with the velocity after the kick and with the score cancel or have the right sign. -/
theorem absorb {M h c ϑ w : ℝ} (hw : w = M * h ^ 2) (w0 : 0 ≤ w) (w1 : w ≤ 1 - c) (c0 : 0 ≤ c) (c1 : c ≤ 1) (t0 : 0 ≤ ϑ) (t1 : ϑ ≤ 1 / 32)
    {σ : ℝ} (hσ : σ ^ 2 = 1 - c ^ 2) (sy v₁ : E) :
    -((1 + c) / 4 * ‖v₁‖ ^ 2) - h ^ 2 * (1 + c) / 4 * ‖sy‖ ^ 2 + M * h ^ 2 * (1 + c) ^ 2 / 8 * ‖v₁‖ ^ 2 + kc c * c ^ 2 * ‖v₁‖ ^ 2 +
      ϑ * ‖(-(h / 2 * σ)) • sy + (σ * (M * h ^ 2 * (1 + c) / 4 + 2 * kc c * c)) • v₁‖ ^ 2 ≤ 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = M * h ^ 2 * (1 + c) / 4 + 2 * kc c * c := ⟨_, rfl⟩
  have b : ‖(-(h / 2 * σ)) • sy + (σ * g) • v₁‖ ^ 2 ≤ 2 * ((h / 2) ^ 2 * (1 - c ^ 2) * ‖sy‖ ^ 2) + 2 * ((1 - c ^ 2) * g ^ 2 * ‖v₁‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ ((-(h / 2 * σ)) • sy) ((σ * g) • v₁)
    have a1 : ‖(-(h / 2 * σ)) • sy‖ ^ 2 = (h / 2) ^ 2 * (1 - c ^ 2) * ‖sy‖ ^ 2 := by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, ← hσ]; ring
    have a2 : ‖(σ * g) • v₁‖ ^ 2 = (1 - c ^ 2) * g ^ 2 * ‖v₁‖ ^ 2 := by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, ← hσ]; ring
    rw [← a1, ← a2]
    nlinarith [mul_self_nonneg ‖(-(h / 2 * σ)) • sy - (σ * g) • v₁‖]
  have q0 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have g0 : 0 ≤ g := by rw [hg, ← hw]; have := (kc_bd c0 c1).1; positivity
  have g1 : g ≤ (1 + c) / 4 * (5 / 2) := by
    have e : g = (1 + c) / 4 * (w + 2 * (1 + (1 - c ^ 2) / 4) * c) := by rw [hg, hw, kc]; ring
    rw [e]
    have : w + 2 * (1 + (1 - c ^ 2) / 4) * c ≤ 5 / 2 := by nlinarith [mul_nonneg c0 (sq_nonneg c)]
    gcongr
  have g2 : g ^ 2 ≤ (1 + c) / 4 * (25 / 8) := by
    have : g ^ 2 ≤ ((1 + c) / 4 * (5 / 2)) ^ 2 := by gcongr
    nlinarith
  rw [← hg, ← hw]
  have t2 := mul_le_mul_of_nonneg_left b t0
  have s2 := sq_nonneg ‖sy‖
  have v2 := sq_nonneg ‖v₁‖
  -- the score
  have p1 : ϑ * (2 * ((h / 2) ^ 2 * (1 - c ^ 2) * ‖sy‖ ^ 2)) ≤ h ^ 2 * (1 + c) / 4 * ‖sy‖ ^ 2 := by
    have : ϑ * (2 * (1 - c ^ 2)) ≤ 1 + c := by nlinarith [mul_nonneg t0 q0]
    calc _ = ϑ * (2 * (1 - c ^ 2)) * (h ^ 2 / 4 * ‖sy‖ ^ 2) := by ring
      _ ≤ (1 + c) * (h ^ 2 / 4 * ‖sy‖ ^ 2) := by gcongr
      _ = _ := by ring
  -- the velocity
  have p2 : w * (1 + c) ^ 2 / 8 + kc c * c ^ 2 + ϑ * (2 * ((1 - c ^ 2) * g ^ 2)) ≤ (1 + c) / 4 := by
    have a1 : ϑ * (2 * ((1 - c ^ 2) * g ^ 2)) ≤ (1 + c) / 4 * ((1 - c ^ 2) / 4) := by
      calc _ ≤ 1 / 32 * (2 * ((1 - c ^ 2) * ((1 + c) / 4 * (25 / 8)))) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg q0 (by linarith : 0 ≤ 1 + c)]
    have a2 : w * (1 + c) ^ 2 / 8 ≤ (1 + c) / 4 * ((1 - c ^ 2) / 2) := by
      calc _ ≤ (1 - c) * (1 + c) ^ 2 / 8 := by gcongr
        _ = _ := by ring
    have a3 : kc c * c ^ 2 ≤ (1 + c) / 4 * (c ^ 2 + (1 - c ^ 2) / 4) := by
      unfold kc
      have : (1 + (1 - c ^ 2) / 4) * c ^ 2 ≤ c ^ 2 + (1 - c ^ 2) / 4 := by nlinarith [mul_nonneg q0 (sq_nonneg c), mul_nonneg q0 q0]
      calc _ = (1 + c) / 4 * ((1 + (1 - c ^ 2) / 4) * c ^ 2) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  have p3 := mul_le_mul_of_nonneg_right p2 v2
  linarith

theorem exp_le_quad (x : ℝ) : exp x ≤ x + exp (x ^ 2) := by
  have k := add_one_le_exp (x ^ 2)
  rcases le_or_gt |x| 1 with a | a
  · have := abs_le.mp (abs_exp_sub_one_sub_id_le a)
    linarith [this.2]
  · rcases lt_abs.mp a with b | b
    · have : exp x ≤ exp (x ^ 2) := exp_le_exp.mpr (by nlinarith)
      linarith
    · have : exp x ≤ 1 := exp_le_one_iff.mpr (by linarith)
      nlinarith

/-- A bounded random exponent. -/
theorem exp_mean {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {x : β → ℝ} {m X : ℝ} (m0 : 0 ≤ m) (hm : ∑ b, p b * x b ≤ m)
    (hX : ∀ b, |x b| ≤ X) : ∑ b, p b * exp (x b) ≤ exp (m + X ^ 2) := by
  have k : ∀ b, p b * exp (x b) ≤ p b * x b + p b * exp (X ^ 2) := fun b => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((exp_le_quad _).trans (add_le_add le_rfl (exp_le_exp.mpr ?_))) (p0 b)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX b) 2
  refine (sum_le_sum fun b _ => k b).trans ?_
  rw [sum_add_distrib, ← sum_mul, p1, one_mul, exp_add]
  have a1 : 1 ≤ exp (X ^ 2) := one_le_exp (sq_nonneg X)
  have a2 := add_one_le_exp m
  nlinarith

/-- **The energy of the noise.** `R` is any reference for the damping, `nb` bounds the noise and `η` the mean square of the fluctuation of
the damping. The number `r` balances the fluctuation against the part `ω` of the friction. -/
theorem batch_exp {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {x : β → E} {w : β → E} {R v : E} {h ϑ a η nb r ω : ℝ} (h0 : 0 < h)
    (r0 : 0 ≤ r) (ω0 : 0 ≤ ω) (hr : 16 * η ≤ r * ω)
    (t0 : 0 ≤ ϑ) (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (nb0 : 0 ≤ nb) (hx : ∀ b, ‖x b‖ ≤ ‖v‖) (mean : ∑ b, p b • w b = 0) (hw : ∀ b, ‖w b‖ ≤ nb)
    (hη : ∑ b, p b * ‖x b - R‖ ^ 2 ≤ η * ‖v‖ ^ 2) :
    ∑ b, p b * exp (ϑ * (a * ‖x b + h • w b‖ ^ 2)) ≤
      exp (ϑ * (a * ‖v‖ ^ 2 + (ω / 64 + ϑ * h ^ 2 * nb ^ 2) * ‖v‖ ^ 2 + (1 + r) * (h ^ 2 * nb ^ 2))) := by
  have η0 : 0 ≤ η * ‖v‖ ^ 2 := le_trans (sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)) hη
  have e : ∀ b, ‖x b + h • w b‖ ^ 2 ≤ ‖v‖ ^ 2 + 2 * h * ⟪x b, w b⟫ + h ^ 2 * nb ^ 2 := fun b => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]
    have := pow_le_pow_left₀ (norm_nonneg _) (hx b) 2
    have := pow_le_pow_left₀ (norm_nonneg _) (hw b) 2
    have : h ^ 2 * ‖w b‖ ^ 2 ≤ h ^ 2 * nb ^ 2 := by gcongr
    linarith
  have k : ∀ b, p b * exp (ϑ * (a * ‖x b + h • w b‖ ^ 2)) ≤
      exp (ϑ * (a * ‖v‖ ^ 2 + a * (h ^ 2 * nb ^ 2))) * (p b * exp (ϑ * (a * (2 * h * ⟪x b, w b⟫)))) := fun b => by
    rw [show ∀ x y : ℝ, exp x * (p b * exp y) = p b * exp (x + y) from fun x y => by rw [exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (p0 b)
    calc _ ≤ ϑ * (a * (‖v‖ ^ 2 + 2 * h * ⟪x b, w b⟫ + h ^ 2 * nb ^ 2)) := by have := e b; gcongr
      _ = _ := by ring
  refine (sum_le_sum fun b _ => k b).trans ?_
  rw [← mul_sum]
  -- the mean of the exponent
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (1 + 2 * r) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε * (1 + 2 * r) = 1 := by rw [hε]; field_simp
  have εη : ε / 2 * (η * ‖v‖ ^ 2) ≤ ω / 64 * ‖v‖ ^ 2 := by
    have : ε * r ≤ 1 / 2 := by linarith
    have h1 : ε * (16 * η) ≤ ε * (r * ω) := by gcongr
    have h2 : ε * r * ω ≤ 1 / 2 * ω := by gcongr
    have h3 : ε / 2 * η ≤ ω / 64 := by linarith
    calc _ = ε / 2 * η * ‖v‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hm : ∑ b, p b * (ϑ * (a * (2 * h * ⟪x b, w b⟫))) ≤ ϑ * (ω / 64 * ‖v‖ ^ 2 + (1 / 2 + r) * (h ^ 2 * nb ^ 2)) := by
    have z : ∑ b, p b * ⟪R, w b⟫ = 0 := by
      have : ∑ b, p b * ⟪R, w b⟫ = ⟪R, ∑ b, p b • w b⟫ := by
        rw [inner_sum]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_right]
      rw [this, mean, inner_zero_right]
    have j : ∀ b, p b * (ϑ * (a * (2 * h * ⟪x b, w b⟫))) ≤
        ϑ * (ε / 2 * (p b * ‖x b - R‖ ^ 2) + p b * ((1 / 2 + r) * (h ^ 2 * nb ^ 2))) + ϑ * a * 2 * h * (p b * ⟪R, w b⟫) := fun b => by
      have q : ⟪x b, w b⟫ = ⟪x b - R, w b⟫ + ⟪R, w b⟫ := by rw [inner_sub_left]; ring
      have q1 : a * (2 * h * ⟪x b - R, w b⟫) ≤ ε / 2 * ‖x b - R‖ ^ 2 + (1 / 2 + r) * (h ^ 2 * nb ^ 2) := by
        have r1 : ⟪x b - R, w b⟫ ≤ ‖x b - R‖ * nb := (real_inner_le_norm _ _).trans (by gcongr; exact hw b)
        have e2 : 2 * ε * (ε / 2 * ‖x b - R‖ ^ 2 + (1 / 2 + r) * (h ^ 2 * nb ^ 2)) = (ε * ‖x b - R‖) ^ 2 + ε * (1 + 2 * r) * (h * nb) ^ 2 := by ring
        have e3 : ‖x b - R‖ * (h * nb) ≤ ε / 2 * ‖x b - R‖ ^ 2 + (1 / 2 + r) * (h ^ 2 * nb ^ 2) := by
          refine le_of_mul_le_mul_left ?_ (show 0 < 2 * ε by positivity)
          rw [e2, ε1]; nlinarith [sq_nonneg (ε * ‖x b - R‖ - h * nb)]
        calc _ ≤ a * (2 * h * (‖x b - R‖ * nb)) := by gcongr
          _ ≤ 1 / 2 * (2 * h * (‖x b - R‖ * nb)) := by gcongr
          _ = ‖x b - R‖ * (h * nb) := by ring
          _ ≤ _ := e3
      rw [q]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1 t0) (p0 b)
      linarith
    refine (sum_le_sum fun b _ => j b).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, z, mul_zero, add_zero, sum_add_distrib, ← mul_sum, ← sum_mul, p1, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ t0
    have := mul_le_mul_of_nonneg_left hη (show 0 ≤ ε / 2 by positivity)
    linarith
  have hX : ∀ b, |ϑ * (a * (2 * h * ⟪x b, w b⟫))| ≤ ϑ * (h * (‖v‖ * nb)) := fun b => by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg a0, abs_of_pos h0, abs_two]
    have r1 : |⟪x b, w b⟫| ≤ ‖v‖ * nb := (abs_real_inner_le_norm _ _).trans (by gcongr; exacts [hx b, hw b])
    calc _ ≤ ϑ * (1 / 2 * (2 * h * (‖v‖ * nb))) := by gcongr
      _ = _ := by ring
  have m0 : 0 ≤ ϑ * (ω / 64 * ‖v‖ ^ 2 + (1 / 2 + r) * (h ^ 2 * nb ^ 2)) := by positivity
  refine (mul_le_mul_of_nonneg_left (exp_mean p0 p1 m0 hm hX) (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have : ϑ * (a * (h ^ 2 * nb ^ 2)) ≤ ϑ * (1 / 2 * (h ^ 2 * nb ^ 2)) := by gcongr
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The drift of the energy.** After a step the exponential moment gains at most `C = (1 + r) h² nb² + (3/2)(1 - c²) D` and loses a
multiple of `(1 - c²) |v|²`. The bound holds for every damping with `|K v| ≤ |v|`. Its fluctuation over the batches enters through `r`. -/
theorem energy_drift {U : E → ℝ} {s : E → E} {n : β → E → E} {K : β → E → E →L[ℝ] E} {M h c σ ϑ η nb r : ℝ} {p : β → ℝ} {R : E → E → E}
    (hU : Smooth U s M) (M0 : 0 ≤ M) (h0 : 0 < h) (hM : M * h ^ 2 ≤ 1 - c) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2)
    (t0 : 0 ≤ ϑ) (t1 : ϑ ≤ 1 / 32) (nb0 : 0 ≤ nb) (t2 : 64 * ϑ * (h ^ 2 * nb ^ 2) ≤ 1 - c ^ 2) (r0 : 0 ≤ r)
    (hr : 16 * η ≤ r * (1 - c ^ 2))
    (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (mean : ∀ x, ∑ b, p b • n b x = 0) (hn : ∀ b x, ‖n b x‖ ≤ nb) (hK : ∀ b x v, ‖K b x v‖ ≤ ‖v‖)
    (sq : ∀ x v, ∑ b, p b * ‖K b x v - R x v‖ ^ 2 ≤ η * ‖v‖ ^ 2) (z : E × E) :
    ∑ b, ENNReal.ofReal (p b) * ∫⁻ ζ, ENNReal.ofReal (exp (ϑ * En U (kc c) h (Fs s n K h c σ (z, (b, ζ))))) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (ϑ * (En U (kc c) h z - (1 - c ^ 2) / 32 * ‖z.2‖ ^ 2 +
        ((1 + r) * (h ^ 2 * nb ^ 2) + 3 / 2 * (1 - c ^ 2) * Module.finrank ℝ E)))) := by
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact Nat.cast_nonneg _
  have q0 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have kb := kc_bd c0 c1
  have w0 : 0 ≤ M * h ^ 2 := by positivity
  have one : ∀ b, ∫⁻ ζ, ENNReal.ofReal (exp (ϑ * En U (kc c) h (Fs s n K h c σ (z, (b, ζ))))) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (ϑ * (U y + 3 / 2 * (1 - c ^ 2) * D)) * exp (ϑ * ((1 + c) / 4 * ‖K b y z.2 + h • n b y‖ ^ 2))) := fun b => by
    have hv : vk s n K h b y z.2 = (K b y z.2 + h • n b y) + h • s y := by unfold vk; module
    have g := gauss_quad (E := E) t0 (show 0 ≤ σ ^ 2 * (kc c + M * h ^ 2 / 8) by have := kb.1; positivity)
      (by rw [hσ]; nlinarith [mul_nonneg t0 q0, kb.1, kb.2]) _
      (F := fun ζ => En U (kc c) h (Fs s n K h c σ (z, (b, ζ)))) (fun ζ => by
        rw [En, Fs_mid, Fs_vel, ← hy]
        exact quad hU y _ _ hv ζ (kc c))
    refine g.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← exp_add, ← hD]
    refine exp_le_exp.mpr ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ t0
    have a := absorb (h := h) (c := c) rfl w0 hM c0 c1 t0 t1 hσ (s y) (vk s n K h b y z.2)
    have d : 2 * (σ ^ 2 * (kc c + M * h ^ 2 / 8)) * D ≤ 3 / 2 * (1 - c ^ 2) * D := by
      refine mul_le_mul_of_nonneg_right ?_ D0
      rw [hσ]
      have : kc c + M * h ^ 2 / 8 ≤ 3 / 4 := by linarith [kb.2]
      nlinarith
    linarith
  calc _ ≤ ∑ b, ENNReal.ofReal (p b) *
        ENNReal.ofReal (exp (ϑ * (U y + 3 / 2 * (1 - c ^ 2) * D)) * exp (ϑ * ((1 + c) / 4 * ‖K b y z.2 + h • n b y‖ ^ 2))) :=
        sum_le_sum fun b _ => by gcongr; exact one b
    _ = ENNReal.ofReal (exp (ϑ * (U y + 3 / 2 * (1 - c ^ 2) * D)) *
        ∑ b, p b * exp (ϑ * ((1 + c) / 4 * ‖K b y z.2 + h • n b y‖ ^ 2))) := by
        rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (exp_pos _).le (mul_nonneg (p0 b) (exp_pos _).le)]
        refine sum_congr rfl fun b _ => ?_
        rw [← ENNReal.ofReal_mul (p0 b)]; congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have be := batch_exp p0 p1 h0 r0 q0 hr t0 (show 0 ≤ (1 + c) / 4 by positivity) (by linarith) nb0 (fun b => hK b y z.2) (mean y)
          (fun b => hn b y) (sq y z.2)
        refine (mul_le_mul_of_nonneg_left be (exp_pos _).le).trans ?_
        rw [← exp_add]
        refine exp_le_exp.mpr ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ t0
        rw [En, ← hy, ← hD]
        have v0 := sq_nonneg ‖z.2‖
        have e1 : (1 + c) / 4 + ((1 - c ^ 2) / 64 + ϑ * h ^ 2 * nb ^ 2) + (1 - c ^ 2) / 32 ≤ kc c := by
          have : ϑ * h ^ 2 * nb ^ 2 ≤ (1 - c ^ 2) / 64 := by linarith
          unfold kc
          nlinarith [mul_nonneg c0 q0]
        have := mul_le_mul_of_nonneg_right e1 v0
        linarith

end RTS.RateEnergy
