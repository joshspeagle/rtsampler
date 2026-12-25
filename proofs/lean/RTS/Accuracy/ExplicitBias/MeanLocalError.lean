import RTS.Accuracy.ExplicitBias.TwoHalvesNoiseStep
import RTS.Accuracy.ExplicitBias.StepSizeMeans
import RTS.Accuracy.ExplicitBias.LocalPathError

/-!
# The mean local error of a step (paper: `thm:explicit-bias`)

`Eb` is the bound of `NearPath.step_err` on the error of the velocity for one batch, `Pb` that on the additional error of the position.
`sum_ev` takes the mean over the batch, and `mean_err` the mean over the position and the velocity under the target. All terms have the
order `h³`. The term with the Lipschitz constant `L` of the damping, which is of order `h²` itself, is kept apart.
-/

open Finset Real MeasureTheory ProbabilityTheory

namespace RTS.NearErr

open NearPath NearOp NearAvg

/-- The error of the velocity for a batch with the noise `N`. The sizes of the score and of the velocity are `a` and `v`. -/
noncomputable def Eb (M M₃ h a v N dK dn k k' : ℝ) : ℝ :=
  dK + h * dn + k' * (Sb M (h / 2) a v * (h / 2)) + M * (k * v + h * N) * ((h / 2) ^ 2 / 2) +
    (M₃ * (Ub M (h / 2) a v ^ 2 + Ub M (h / 2) a (v + h * N) ^ 2) + M * (Sb M (h / 2) a v + Sb M (h / 2) a (v + h * N))) * ((h / 2) ^ 3 / 6) +
    M * Sb M (h / 2) a v * (h / 2) ^ 3

/-- The additional error of the position. -/
noncomputable def Pb (M h a v N : ℝ) : ℝ := M * (Ub M (h / 2) a v + Ub M (h / 2) a (v + h * N)) * ((h / 2) ^ 3 / 3)

/-- The mean of `Eb` over the batches. -/
noncomputable def Ev (M M₃ h η L ℓ a v : ℝ) : ℝ :=
  2 / 15 * L * h ^ 2 * (a * v + M * (h / 2) * v ^ 2) + 2 / 15 * ℓ * h ^ 3 * (a + M * (h / 2) * v) +
    8 / 25 * (h ^ 2 * η ^ 2) * h * (a + M * (h / 2) * v) + M * h ^ 2 / 8 * (3 / 5 * (h ^ 2 * η ^ 2) * v + h * η) +
    M₃ * h ^ 3 / 48 * (512 / 225 * (3 * v ^ 2 + 2 * (h ^ 2 * η ^ 2)) + 64 / 225 * h ^ 2 * a ^ 2) +
    M * h ^ 3 / 45 * (2 * a + M * (h / 2) * (2 * v + h * η)) + 2 / 15 * M * h ^ 3 * (a + M * (h / 2) * v)

/-- The mean of `Pb` over the batches. -/
noncomputable def Pv (M h η a v : ℝ) : ℝ := M * h ^ 3 / 24 * (16 / 15 * (2 * v + h * η) + 8 / 15 * h * a)

theorem mean1 {β : Type*} [Fintype β] {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {f : β → ℝ} {q : ℝ} (q0 : 0 ≤ q)
    (h : ∑ b, p b * f b ^ 2 ≤ q ^ 2) : ∑ b, p b * f b ≤ q := abs_le_of_sq_le_sq' ((mean_sq p0 p1 f).trans h) q0 |>.2

theorem Ub_le {M h a u : ℝ} (u0 : 0 ≤ u) (hM : M * h ^ 2 ≤ 1 / 2) : Ub M (h / 2) a u ≤ 16 / 15 * u + 4 / 15 * (h * a) := by
  have := mul_le_mul_of_nonneg_right hM u0
  unfold Ub Sb; nlinarith

section sums

variable {β : Type*} [Fintype β] {p : β → ℝ} {a v M M₃ h η L ℓ : ℝ} {N dK dn k k' : β → ℝ}

theorem sum_pv (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (v0 : 0 ≤ v) (M0 : 0 ≤ M) (h0 : 0 ≤ h) (η0 : 0 ≤ η)
    (hM : M * h ^ 2 ≤ 1 / 2) (N0 : ∀ b, 0 ≤ N b) (hN : ∑ b, p b * N b ^ 2 ≤ η ^ 2) : ∑ b, p b * Pb M h a v (N b) ≤ Pv M h η a v := by
  have pt : ∀ b, Pb M h a v (N b) ≤ M * h ^ 3 / 24 * (32 / 15 * v + 8 / 15 * h * a) + M * h ^ 3 / 24 * (16 / 15 * h) * N b := fun b => by
    have h1 := Ub_le (a := a) v0 hM
    have h2 := Ub_le (a := a) (u := v + h * N b) (by have := N0 b; positivity) hM
    have h3 : 0 ≤ M * ((h / 2) ^ 3 / 3) := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h3
    unfold Pb
    linarith
  calc _ ≤ ∑ b, (p b * (M * h ^ 3 / 24 * (32 / 15 * v + 8 / 15 * h * a)) + M * h ^ 3 / 24 * (16 / 15 * h) * (p b * N b)) :=
        sum_le_sum fun b _ => by have := mul_le_mul_of_nonneg_left (pt b) (p0 b); linarith
    _ = M * h ^ 3 / 24 * (32 / 15 * v + 8 / 15 * h * a) + M * h ^ 3 / 24 * (16 / 15 * h) * ∑ b, p b * N b := by
        rw [sum_add_distrib, ← sum_mul, p1, one_mul, mul_sum]
    _ ≤ M * h ^ 3 / 24 * (32 / 15 * v + 8 / 15 * h * a) + M * h ^ 3 / 24 * (16 / 15 * h) * η := by
        gcongr; exact mean1 p0 p1 η0 hN
    _ = _ := by unfold Pv; ring

/-- **The mean over the batches.** -/
theorem sum_ev (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (a0 : 0 ≤ a) (v0 : 0 ≤ v) (M0 : 0 ≤ M) (M30 : 0 ≤ M₃) (h0 : 0 ≤ h) (η0 : 0 ≤ η)
    (L0 : 0 ≤ L) (ℓ0 : 0 ≤ ℓ) (hM : M * h ^ 2 ≤ 1 / 2) (N0 : ∀ b, 0 ≤ N b) (hN : ∑ b, p b * N b ^ 2 ≤ η ^ 2)
    (hk : ∑ b, p b * k b ^ 2 ≤ (3 / 5 * (h ^ 2 * η ^ 2)) ^ 2) (hk' : ∑ b, p b * k' b ^ 2 ≤ (3 / 5 * (h ^ 2 * η ^ 2)) ^ 2)
    {R : ℝ} (R0 : 0 ≤ R) (hR : R ≤ Sb M (h / 2) a v * ((h / 2) ^ 2 / 2)) (hdK : ∑ b, p b * dK b ^ 2 ≤ (L * v * R) ^ 2)
    (hdn : ∑ b, p b * dn b ^ 2 ≤ ℓ ^ 2 * R ^ 2) :
    ∑ b, p b * Eb M M₃ h a v (N b) (dK b) (dn b) (k b) (k' b) ≤ Ev M M₃ h η L ℓ a v := by
  obtain ⟨T, hT⟩ : ∃ T, T = a + M * (h / 2) * v := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have pt : ∀ b, Eb M M₃ h a v (N b) (dK b) (dn b) (k b) (k' b) ≤ dK b + h * dn b + 8 / 15 * h * T * k' b + M * h ^ 2 / 8 * v * k b +
      (M * h ^ 3 / 8 + M ^ 2 * h ^ 5 / 90) * N b + M₃ * h ^ 5 * (64 / 675) * N b ^ 2 +
      (M₃ * (h ^ 3 / 48) * (512 / 225 * (3 * v ^ 2) + 64 / 225 * h ^ 2 * a ^ 2) + M * (h ^ 3 / 48) * (32 / 15 * T) + 2 / 15 * M * h ^ 3 * T) := fun b => by
    have n0 := N0 b
    have u0 : 0 ≤ v + h * N b := by positivity
    have w1 := Ub_nonneg M0 (by linarith : 0 ≤ h / 2) a0 v0
    have w2 := Ub_nonneg M0 (by linarith : 0 ≤ h / 2) a0 u0
    have sq : ∀ u, 0 ≤ u → 0 ≤ Ub M (h / 2) a u → Ub M (h / 2) a u ^ 2 ≤ 512 / 225 * u ^ 2 + 32 / 225 * (h ^ 2 * a ^ 2) := fun u u0 w0 => by
      have := pow_le_pow_left₀ w0 (Ub_le (a := a) u0 hM) 2
      nlinarith [sq_nonneg (16 / 15 * u - 4 / 15 * (h * a))]
    have q1 := sq v v0 w1
    have q2 := sq _ u0 w2
    have q3 : (v + h * N b) ^ 2 ≤ 2 * v ^ 2 + 2 * (h ^ 2 * N b ^ 2) := by nlinarith [sq_nonneg (v - h * N b)]
    have q4 : Ub M (h / 2) a v ^ 2 + Ub M (h / 2) a (v + h * N b) ^ 2 ≤ 512 / 225 * (3 * v ^ 2 + 2 * (h ^ 2 * N b ^ 2)) + 64 / 225 * (h ^ 2 * a ^ 2) := by
      linarith
    have q5 := mul_le_mul_of_nonneg_left q4 (show 0 ≤ M₃ * (h ^ 3 / 48) by positivity)
    unfold Eb
    rw [show Sb M (h / 2) a v = 16 / 15 * T by rw [hT]; rfl, show Sb M (h / 2) a (v + h * N b) = 16 / 15 * (T + M * h ^ 2 / 2 * N b) by
      rw [hT]; unfold Sb; ring]
    linarith
  have q0 : 0 ≤ 3 / 5 * (h ^ 2 * η ^ 2) := by positivity
  have s1 := mean1 p0 p1 (by positivity) hdK
  have s2 := mean1 p0 p1 (q := ℓ * R) (by positivity) (hdn.trans (le_of_eq (by ring)))
  have s3 := mean1 p0 p1 q0 hk'
  have s4 := mean1 p0 p1 q0 hk
  have s5 := mean1 p0 p1 η0 hN
  have hR' : R ≤ 2 / 15 * h ^ 2 * T := hR.trans (le_of_eq (by rw [show Sb M (h / 2) a v = 16 / 15 * T by rw [hT]; rfl]; ring))
  calc _ ≤ ∑ b, (p b * dK b + h * (p b * dn b) + 8 / 15 * h * T * (p b * k' b) + M * h ^ 2 / 8 * v * (p b * k b) +
        (M * h ^ 3 / 8 + M ^ 2 * h ^ 5 / 90) * (p b * N b) + M₃ * h ^ 5 * (64 / 675) * (p b * N b ^ 2) +
        p b * (M₃ * (h ^ 3 / 48) * (512 / 225 * (3 * v ^ 2) + 64 / 225 * h ^ 2 * a ^ 2) + M * (h ^ 3 / 48) * (32 / 15 * T) + 2 / 15 * M * h ^ 3 * T)) :=
        sum_le_sum fun b _ => by have := mul_le_mul_of_nonneg_left (pt b) (p0 b); linarith
    _ = ∑ b, p b * dK b + h * ∑ b, p b * dn b + 8 / 15 * h * T * ∑ b, p b * k' b + M * h ^ 2 / 8 * v * ∑ b, p b * k b +
        (M * h ^ 3 / 8 + M ^ 2 * h ^ 5 / 90) * ∑ b, p b * N b + M₃ * h ^ 5 * (64 / 675) * ∑ b, p b * N b ^ 2 +
        (M₃ * (h ^ 3 / 48) * (512 / 225 * (3 * v ^ 2) + 64 / 225 * h ^ 2 * a ^ 2) + M * (h ^ 3 / 48) * (32 / 15 * T) + 2 / 15 * M * h ^ 3 * T) := by
        simp only [sum_add_distrib, mul_sum]
        rw [← sum_mul, p1, one_mul]
    _ ≤ L * v * (2 / 15 * h ^ 2 * T) + h * (ℓ * (2 / 15 * h ^ 2 * T)) + 8 / 15 * h * T * (3 / 5 * (h ^ 2 * η ^ 2)) +
        M * h ^ 2 / 8 * v * (3 / 5 * (h ^ 2 * η ^ 2)) + (M * h ^ 3 / 8 + M ^ 2 * h ^ 5 / 90) * η + M₃ * h ^ 5 * (64 / 675) * η ^ 2 +
        (M₃ * (h ^ 3 / 48) * (512 / 225 * (3 * v ^ 2) + 64 / 225 * h ^ 2 * a ^ 2) + M * (h ^ 3 / 48) * (32 / 15 * T) + 2 / 15 * M * h ^ 3 * T) := by
        have r1 := s1.trans (mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ L * v))
        have r2 := s2.trans (mul_le_mul_of_nonneg_left hR' ℓ0)
        gcongr
    _ = _ := by rw [hT]; unfold Ev; ring

end sums

/-- The numbers in the mean over the position and the velocity, for `S = √D` and `A = √(M D)`. -/
theorem num_ev {M M₃ h η L ℓ A S D : ℝ} (M0 : 0 ≤ M) (M30 : 0 ≤ M₃) (h0 : 0 ≤ h) (η0 : 0 ≤ η) (L0 : 0 ≤ L) (ℓ0 : 0 ≤ ℓ) (A0 : 0 ≤ A)
    (hM : M * h ^ 2 ≤ 1 / 2) (hη : h * η ≤ 1) (S1 : 1 ≤ S) (hS : S ^ 2 = D) (hA : A ^ 2 = M * D) :
    (M * h ^ 3 * η / 8 + M₃ * h ^ 3 / 48 * (1024 / 225) * (h ^ 2 * η ^ 2) + M * h ^ 3 / 45 * (M * (h / 2) * (h * η))) +
      (2 / 15 * ℓ * h ^ 3 + 8 / 25 * (h ^ 2 * η ^ 2) * h + 2 / 45 * M * h ^ 3 + 2 / 15 * M * h ^ 3) * A +
      ((2 / 15 * ℓ * h ^ 3 + 8 / 25 * (h ^ 2 * η ^ 2) * h + 2 / 15 * M * h ^ 3) * (M * (h / 2)) + M * h ^ 2 / 8 * (3 / 5 * (h ^ 2 * η ^ 2)) +
        M * h ^ 3 / 45 * (M * h)) * S +
      2 / 15 * L * h ^ 2 * (A * S) + (2 / 15 * L * h ^ 2 * (M * (h / 2)) + M₃ * h ^ 3 / 48 * (1536 / 225)) * (7 / 4 * D) +
      M₃ * h ^ 3 / 48 * (64 / 225 * h ^ 2) * (21 / 5 * (M * D)) ≤
    h ^ 3 * (M * A / 3 + 2 / 5 * (M₃ * D) + 3 / 5 * (η ^ 2 * A) + ℓ * A / 5) + 2 / 9 * (L * (A * S)) * h ^ 2 ∧
    M * h ^ 3 / 24 * (16 / 15 * (h * η)) + M * h ^ 3 / 24 * (8 / 15 * h) * A + M * h ^ 3 / 24 * (32 / 15) * S ≤ h ^ 3 * (M * S / 6) := by
  have D1 : 1 ≤ D := by nlinarith
  have S0 : 0 ≤ S := by linarith
  have t1 : h * M * S ≤ 0.708 * A := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e : (h * M * S) ^ 2 = M * h ^ 2 * A ^ 2 := by rw [hA, ← hS]; ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg A)]
  have t2 : h * A ≤ 0.708 * S := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e : (h * A) ^ 2 = M * h ^ 2 * S ^ 2 := by rw [mul_pow, hA, ← hS]; ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg S)]
  have t3 : h * η ≤ S := hη.trans S1
  have k0 : 0 ≤ h ^ 2 * η ^ 2 := by positivity
  have k1 : h ^ 2 * η ^ 2 ≤ D := by
    have : (h * η) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hη
    nlinarith
  have t4 : 2 * (M * η) ≤ M * A + η ^ 2 * A := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e : (M * A + η ^ 2 * A) ^ 2 = (M * A - η ^ 2 * A) ^ 2 + 4 * (M * η) ^ 2 * D := by
      have : (M * A + η ^ 2 * A) ^ 2 = (M * A - η ^ 2 * A) ^ 2 + 4 * M * η ^ 2 * A ^ 2 := by ring
      rw [this, hA]; ring
    rw [e]; nlinarith [sq_nonneg (M * A - η ^ 2 * A), mul_le_mul_of_nonneg_left D1 (sq_nonneg (M * η))]
  have h3 : 0 ≤ h ^ 3 := by positivity
  constructor
  · have g1 : 2 / 15 * L * h ^ 2 * (A * S) + 2 / 15 * L * h ^ 2 * (M * (h / 2)) * (7 / 4 * D) ≤ 2 / 9 * (L * (A * S)) * h ^ 2 := by
      have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ L * h ^ 2 * S by positivity)
      have e : 2 / 15 * L * h ^ 2 * (M * (h / 2)) * (7 / 4 * D) = 7 / 60 * (L * h ^ 2 * S * (h * M * S)) := by rw [← hS]; ring
      rw [e]
      nlinarith [show 0 ≤ L * h ^ 2 * S * A by positivity]
    have g2 : 2 / 15 * ℓ * h ^ 3 * A + 2 / 15 * ℓ * h ^ 3 * (M * (h / 2)) * S ≤ h ^ 3 * (ℓ * A / 5) := by
      have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ ℓ * h ^ 3 by positivity)
      nlinarith [show 0 ≤ ℓ * h ^ 3 * A by positivity]
    have g3 : 8 / 25 * (h ^ 2 * η ^ 2) * h * A + 8 / 25 * (h ^ 2 * η ^ 2) * h * (M * (h / 2)) * S + M * h ^ 2 / 8 * (3 / 5 * (h ^ 2 * η ^ 2)) * S ≤
        0.49 * (h ^ 3 * (η ^ 2 * A)) := by
      have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ h ^ 3 * η ^ 2 by positivity)
      nlinarith [show 0 ≤ h ^ 3 * η ^ 2 * A by positivity]
    have g4 : M₃ * h ^ 3 / 48 * (1024 / 225) * (h ^ 2 * η ^ 2) + M₃ * h ^ 3 / 48 * (1536 / 225) * (7 / 4 * D) +
        M₃ * h ^ 3 / 48 * (64 / 225 * h ^ 2) * (21 / 5 * (M * D)) ≤ h ^ 3 * (2 / 5 * (M₃ * D)) := by
      have c0 : 0 ≤ M₃ * h ^ 3 := by positivity
      have a1 := mul_le_mul_of_nonneg_left k1 c0
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ D)) c0
      nlinarith [mul_nonneg c0 (by linarith : 0 ≤ D)]
    have g5 : M * h ^ 3 * η / 8 + M * h ^ 3 / 45 * (M * (h / 2) * (h * η)) + (2 / 45 * M * h ^ 3 + 2 / 15 * M * h ^ 3) * A +
        2 / 15 * M * h ^ 3 * (M * (h / 2)) * S + M * h ^ 3 / 45 * (M * h) * S ≤ h ^ 3 * (M * A / 3) + h ^ 3 * (η ^ 2 * A) / 16 := by
      have c0 : 0 ≤ M * h ^ 3 := by positivity
      have a1 := mul_le_mul_of_nonneg_left t1 c0
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t3 (show 0 ≤ M * h by positivity)) c0
      have a3 := mul_le_mul_of_nonneg_left t4 h3
      nlinarith [mul_nonneg c0 A0]
    nlinarith [show 0 ≤ h ^ 3 * (η ^ 2 * A) by positivity]
  · have c0 : 0 ≤ M * h ^ 3 := by positivity
    have a1 := mul_le_mul_of_nonneg_left t2 c0
    have a2 := mul_le_mul_of_nonneg_left t3 c0
    nlinarith [mul_nonneg c0 S0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ : ℝ} {x₀ : E} {pr : Measure E}

/-- **The mean over the target** of the local error, with the weights `P` for the velocity and `Lx` for the position. -/
theorem mean_err (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) {ϑ h η L ℓ P Lx : ℝ} (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1)
    (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (h0 : 0 ≤ h) (η0 : 0 ≤ η) (L0 : 0 ≤ L) (ℓ0 : 0 ≤ ℓ) (P0 : 0 ≤ P) (Lx0 : 0 ≤ Lx)
    (hM : M * h ^ 2 ≤ 1 / 2) (hη : h * η ≤ 1) :
    Integrable (fun w : E × E => (P * Ev M M₃ h η L ℓ ‖s w.1‖ ‖w.2‖ + Lx * Pv M h η ‖s w.1‖ ‖w.2‖) *
      (exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2))) (pr.prod (stdGaussian E)) ∧
    ∫ w : E × E, (P * Ev M M₃ h η L ℓ ‖s w.1‖ ‖w.2‖ + Lx * Pv M h η ‖s w.1‖ ‖w.2‖) * (exp (ϑ * U w.1) * exp (ϑ * ‖w.2‖ ^ 2)) ∂pr.prod (stdGaussian E) ≤
      (P * (h ^ 3 * (M * √(M * Module.finrank ℝ E) / 3 + 2 / 5 * (M₃ * Module.finrank ℝ E) + 3 / 5 * (η ^ 2 * √(M * Module.finrank ℝ E)) +
        ℓ * √(M * Module.finrank ℝ E) / 5) + 2 / 9 * (L * (√(M * Module.finrank ℝ E) * √(Module.finrank ℝ E))) * h ^ 2) +
        Lx * (h ^ 3 * (M * √(Module.finrank ℝ E) / 6))) * exp (4 * ϑ * Module.finrank ℝ E) := by
  have M0 := Q.T.M0.le
  have M30 := Q.M30
  obtain ⟨n1, n2⟩ := num_ev (A := √(M * Module.finrank ℝ E)) (S := √(Module.finrank ℝ E)) (D := Module.finrank ℝ E) M0 M30 h0 η0 L0 ℓ0
    (sqrt_nonneg _) hM hη (one_le_sqrt.mpr D1) (sq_sqrt (by linarith)) (sq_sqrt (by positivity))
  have k := Q.mean_poly hp θ0 θ1 D1
    (a₀ := P * (M * h ^ 3 * η / 8 + M₃ * h ^ 3 / 48 * (1024 / 225) * (h ^ 2 * η ^ 2) + M * h ^ 3 / 45 * (M * (h / 2) * (h * η))) +
      Lx * (M * h ^ 3 / 24 * (16 / 15 * (h * η))))
    (a₁ := P * (2 / 15 * ℓ * h ^ 3 + 8 / 25 * (h ^ 2 * η ^ 2) * h + 2 / 45 * M * h ^ 3 + 2 / 15 * M * h ^ 3) + Lx * (M * h ^ 3 / 24 * (8 / 15 * h)))
    (a₂ := P * ((2 / 15 * ℓ * h ^ 3 + 8 / 25 * (h ^ 2 * η ^ 2) * h + 2 / 15 * M * h ^ 3) * (M * (h / 2)) + M * h ^ 2 / 8 * (3 / 5 * (h ^ 2 * η ^ 2)) +
        M * h ^ 3 / 45 * (M * h)) + Lx * (M * h ^ 3 / 24 * (32 / 15)))
    (a₃ := P * (2 / 15 * L * h ^ 2)) (a₄ := P * (2 / 15 * L * h ^ 2 * (M * (h / 2)) + M₃ * h ^ 3 / 48 * (1536 / 225)))
    (a₅ := P * (M₃ * h ^ 3 / 48 * (64 / 225 * h ^ 2)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  have e : ∀ a v : ℝ, P * Ev M M₃ h η L ℓ a v + Lx * Pv M h η a v =
      (P * (M * h ^ 3 * η / 8 + M₃ * h ^ 3 / 48 * (1024 / 225) * (h ^ 2 * η ^ 2) + M * h ^ 3 / 45 * (M * (h / 2) * (h * η))) +
      Lx * (M * h ^ 3 / 24 * (16 / 15 * (h * η)))) +
      (P * (2 / 15 * ℓ * h ^ 3 + 8 / 25 * (h ^ 2 * η ^ 2) * h + 2 / 45 * M * h ^ 3 + 2 / 15 * M * h ^ 3) + Lx * (M * h ^ 3 / 24 * (8 / 15 * h))) * a +
      (P * ((2 / 15 * ℓ * h ^ 3 + 8 / 25 * (h ^ 2 * η ^ 2) * h + 2 / 15 * M * h ^ 3) * (M * (h / 2)) + M * h ^ 2 / 8 * (3 / 5 * (h ^ 2 * η ^ 2)) +
        M * h ^ 3 / 45 * (M * h)) + Lx * (M * h ^ 3 / 24 * (32 / 15))) * v +
      P * (2 / 15 * L * h ^ 2) * (a * v) + P * (2 / 15 * L * h ^ 2 * (M * (h / 2)) + M₃ * h ^ 3 / 48 * (1536 / 225)) * v ^ 2 +
      P * (M₃ * h ^ 3 / 48 * (64 / 225 * h ^ 2)) * a ^ 2 := fun a v => by unfold Ev Pv; ring
  simp only [e]
  refine ⟨k.1, k.2.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
  have r1 := mul_le_mul_of_nonneg_left n1 P0
  have r2 := mul_le_mul_of_nonneg_left n2 Lx0
  linarith

end RTS.NearErr
