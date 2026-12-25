import RTS.Accuracy.Contraction.ContractionAutocorrelation

/-!
# The exact step condition for noise that depends on the position (paper: `prop:contraction-limits`(iii))

Gaussian target of curvature `m`, damping by the constant `κ`, and score noise `R_b x + g_b` that is linear in the position with
`E |R_b d|² = ℓ² |d|²`. `threshold`: two copies with the same randomness approach each other in mean square if and only if
`h² ℓ² < m (1 - c κ) (4 / (1 + c) - m h² / (1 + c κ))`. For `κ = 1` the bound is `m (4 - m h²) tanh (γ h / 2)`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateThreshold

open RatePair RateEnergy RateKernel RateMixing RateTransport ChainStep RandomStep

section linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} [Fintype β] {p : β → ℝ} {R : β → E →L[ℝ] E}
  {c h κ m ℓ : ℝ}

/-- The kick of the difference of two copies: `w` holds the differences of the midpoints and of the velocities. -/
def qb (h κ m : ℝ) (R : β → E →L[ℝ] E) (b : β) (w : E × E) : E := κ • w.2 - (h * m) • w.1 + h • R b w.1

/-- One step of the difference of two copies. -/
noncomputable def Sb (c h κ m : ℝ) (R : β → E →L[ℝ] E) (b : β) (w : E × E) : E × E :=
  (w.1 + (h * (1 + c) / 2) • qb h κ m R b w, c • qb h κ m R b w)

/-- The mean of a function of the difference after one step. -/
def avg (p : β → ℝ) (S : β → E × E → E × E) (φ : E × E → ℝ) (w : E × E) : ℝ := ∑ b, p b * φ (S b w)

/-- **The threshold.** -/
noncomputable def thr (c h κ m : ℝ) : ℝ := m * (1 - c * κ) * (4 / (1 + c) - m * h ^ 2 / (1 + c * κ))

noncomputable def Bf (c h κ m : ℝ) : ℝ := (1 - c * κ) / (h * (1 + c) / 2) - h * m / (1 + c * κ)
noncomputable def Af (c h κ m : ℝ) : ℝ := (h * m + Bf c h κ m * (1 - c * κ)) / (h * (1 + c) / 2)

/-- The quadratic form that changes by a multiple of `|d|²` only. -/
noncomputable def Ga (c h κ m : ℝ) (w : E × E) : ℝ :=
  Af c h κ m * ‖w.1‖ ^ 2 + 2 * (Bf c h κ m * κ) * ⟪w.1, w.2⟫ + κ ^ 2 * ‖w.2‖ ^ 2

/-- The square of the distance. -/
def N2 (w : E × E) : ℝ := ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2

/-- The assumptions on the noise. -/
structure Lin (p : β → ℝ) (R : β → E →L[ℝ] E) (ℓ : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  mean : ∀ d, ∑ b, p b • R b d = 0
  sq : ∀ d, ∑ b, p b * ‖R b d‖ ^ 2 = ℓ ^ 2 * ‖d‖ ^ 2

theorem mean_q (N : Lin p R ℓ) (u : E) (w : E × E) :
    ∑ b, p b * ⟪u, qb h κ m R b w⟫ = ⟪u, κ • w.2 - (h * m) • w.1⟫ ∧
      ∑ b, p b * ‖qb h κ m R b w‖ ^ 2 = ‖κ • w.2 - (h * m) • w.1‖ ^ 2 + h ^ 2 * ℓ ^ 2 * ‖w.1‖ ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, q = κ • w.2 - (h * m) • w.1 := ⟨_, rfl⟩
  have z : ∀ u, ∑ b, p b * ⟪u, R b w.1⟫ = 0 := fun u => by
    have : ∑ b, p b * ⟪u, R b w.1⟫ = ⟪u, ∑ b, p b • R b w.1⟫ := by
      rw [inner_sum]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_right]
    rw [this, N.mean, inner_zero_right]
  constructor
  · have k : ∀ b, p b * ⟪u, qb h κ m R b w⟫ = p b * ⟪u, q⟫ + h * (p b * ⟪u, R b w.1⟫) := fun b => by
      rw [qb, ← hq, inner_add_right, real_inner_smul_right]; ring
    simp only [k]
    rw [sum_add_distrib, ← mul_sum, z, ← sum_mul, N.p1, hq]; ring
  · have k : ∀ b, p b * ‖qb h κ m R b w‖ ^ 2 = p b * ‖q‖ ^ 2 + 2 * h * (p b * ⟪q, R b w.1⟫) + h ^ 2 * (p b * ‖R b w.1‖ ^ 2) := fun b => by
      rw [qb, ← hq, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    simp only [k]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, z, ← sum_mul, N.p1, N.sq, hq]; ring

/-- **The exact change** of the quadratic form over one step. -/
theorem step (N : Lin p R ℓ) (h0 : 0 < h) (c0 : 0 < c) (κ0 : 0 < κ) (w : E × E) :
    avg p (Sb c h κ m R) (Ga c h κ m) w = Ga c h κ m w + (h ^ 2 * ℓ ^ 2 - thr c h κ m) * ‖w.1‖ ^ 2 := by
  have c1 : 0 < 1 + c := by linarith
  have ck : 0 < 1 + c * κ := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = h * (1 + c) / 2 := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = Bf c h κ m := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Af c h κ m := ⟨_, rfl⟩
  have eA : A * θ = h * m + B * (1 - c * κ) := by rw [hA, Af, ← hB, ← hθ]; field_simp
  have eB : B * (1 + c * κ) * θ = (1 - c * κ) * (1 + c * κ) - h * m * θ := by rw [hB, Bf, ← hθ]; field_simp
  have P : A * θ ^ 2 + 2 * (B * κ * c) * θ + κ ^ 2 * c ^ 2 = 1 := by
    have : A * θ ^ 2 + 2 * (B * κ * c) * θ + κ ^ 2 * c ^ 2 = A * θ * θ + 2 * (B * κ * c) * θ + κ ^ 2 * c ^ 2 := by ring
    rw [this, eA]; linarith
  obtain ⟨m1, m2⟩ := mean_q (h := h) (κ := κ) (m := m) N w.1 w
  have k : ∀ b, p b * Ga c h κ m (Sb c h κ m R b w) = p b * (A * ‖w.1‖ ^ 2) + (2 * A * θ + 2 * (B * κ * c)) * (p b * ⟪w.1, qb h κ m R b w⟫) +
      p b * ‖qb h κ m R b w‖ ^ 2 := fun b => by
    obtain ⟨q, hq⟩ : ∃ q, q = qb h κ m R b w := ⟨_, rfl⟩
    have e1 : ‖w.1 + θ • q‖ ^ 2 = ‖w.1‖ ^ 2 + 2 * θ * ⟪w.1, q⟫ + θ ^ 2 * ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    have e2 : ⟪w.1 + θ • q, c • q⟫ = c * ⟪w.1, q⟫ + θ * c * ‖q‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    have e3 : ‖c • q‖ ^ 2 = c ^ 2 * ‖q‖ ^ 2 := by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
    rw [Ga, Sb, ← hA, ← hB, ← hq, ← hθ]
    dsimp only
    rw [e1, e2, e3]
    calc _ = p b * (A * ‖w.1‖ ^ 2) + (2 * A * θ + 2 * (B * κ * c)) * (p b * ⟪w.1, q⟫) +
          p b * ((A * θ ^ 2 + 2 * (B * κ * c) * θ + κ ^ 2 * c ^ 2) * ‖q‖ ^ 2) := by ring
      _ = _ := by rw [P, one_mul]
  unfold avg
  simp only [k]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, m1, m2, ← sum_mul, N.p1, one_mul, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, norm_eq_abs,
    norm_eq_abs, sq_abs, sq_abs, real_inner_comm w.1 w.2, Ga, ← hA, ← hB]
  have eT : thr c h κ m = 2 * h * m * B + (h * m) ^ 2 := by
    rw [thr, hB, Bf]; field_simp; ring
  have x1 : 2 * A * θ + 2 * (B * κ * c) = 2 * (h * m) + 2 * B := by linarith
  rw [eT, x1]; ring

theorem avg_mono (N : Lin p R ℓ) (S : β → E × E → E × E) {φ ψ : E × E → ℝ} (h : ∀ w, φ w ≤ ψ w) (w : E × E) : avg p S φ w ≤ avg p S ψ w :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h _) (N.p0 b)

omit [Fintype β] in
theorem iter_mono [Fintype β] (N : Lin p R ℓ) (S : β → E × E → E × E) {φ ψ : E × E → ℝ} (h : ∀ w, φ w ≤ ψ w) (n : ℕ) (w : E × E) :
    (avg p S)^[n] φ w ≤ (avg p S)^[n] ψ w := by
  induction n generalizing φ ψ with
  | zero => exact h w
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih fun w => avg_mono N S h w

theorem iter_smul (S : β → E × E → E × E) (a : ℝ) (φ : E × E → ℝ) (n : ℕ) (w : E × E) :
    (avg p S)^[n] (fun w => a * φ w) w = a * (avg p S)^[n] φ w := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    have e : avg p S (fun w => a * φ w) = fun w => a * avg p S φ w := by
      funext w
      unfold avg; rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, e]

theorem N2_nonneg (w : E × E) : 0 ≤ N2 w := by unfold N2; positivity

theorem abs_inner_le (w : E × E) : 2 * |⟪w.1, w.2⟫| ≤ N2 w := by
  have := abs_real_inner_le_norm w.1 w.2
  unfold N2; nlinarith [sq_nonneg (‖w.1‖ - ‖w.2‖)]

/-- The form is bounded by the distance. -/
theorem Ga_le (w : E × E) : Ga c h κ m w ≤ (|Af c h κ m| + |Bf c h κ m * κ| + κ ^ 2) * N2 w := by
  have a := abs_inner_le w
  have b := le_abs_self (Bf c h κ m * κ * ⟪w.1, w.2⟫)
  rw [abs_mul] at b
  have c' := mul_le_mul_of_nonneg_left a (abs_nonneg (Bf c h κ m * κ))
  have d := mul_le_mul_of_nonneg_right (le_abs_self (Af c h κ m)) (sq_nonneg ‖w.1‖)
  have e := mul_nonneg (abs_nonneg (Af c h κ m)) (sq_nonneg ‖w.2‖)
  have f := mul_nonneg (sq_nonneg κ) (sq_nonneg ‖w.1‖)
  have g : (|Af c h κ m| + |Bf c h κ m * κ| + κ ^ 2) * N2 w = |Af c h κ m| * ‖w.1‖ ^ 2 + |Af c h κ m| * ‖w.2‖ ^ 2 +
      |Bf c h κ m * κ| * N2 w + κ ^ 2 * ‖w.1‖ ^ 2 + κ ^ 2 * ‖w.2‖ ^ 2 := by unfold N2; ring
  rw [Ga, g]; linarith

/-- **At or above the threshold** the distance of two copies does not go to zero. -/
theorem above (N : Lin p R ℓ) (h0 : 0 < h) (c0 : 0 < c) (κ0 : 0 < κ) (ht : thr c h κ m ≤ h ^ 2 * ℓ ^ 2) (n : ℕ) (f : E) :
    κ ^ 2 * ‖f‖ ^ 2 ≤ (|Af c h κ m| + |Bf c h κ m * κ| + κ ^ 2) * (avg p (Sb c h κ m R))^[n] N2 (0, f) := by
  have up : ∀ (n : ℕ) (w : E × E), Ga c h κ m w ≤ (avg p (Sb c h κ m R))^[n] (Ga c h κ m) w := fun n => by
    induction n with
    | zero => exact fun w => le_rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply]
      refine (ih w).trans (iter_mono N _ (fun w => ?_) n w)
      rw [step N h0 c0 κ0]
      have := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg ‖w.1‖)
      linarith
  have a := (up n (0, f)).trans (iter_mono N _ Ga_le n (0, f))
  rw [iter_smul] at a
  refine le_trans (le_of_eq ?_) a
  simp [Ga]

/-- The determinant of the form. -/
theorem det_eq (h0 : 0 < h) (c0 : 0 < c) (κ0 : 0 < κ) :
    thr c h κ m = (1 - (c * κ) ^ 2) * (Af c h κ m - Bf c h κ m ^ 2) := by
  have c1 : 0 < 1 + c := by linarith
  have ck : 0 < 1 + c * κ := by positivity
  unfold thr Af Bf; field_simp; ring

/-- **Below the threshold** the distance contracts geometrically. -/
theorem below (N : Lin p R ℓ) (h0 : 0 < h) (c0 : 0 < c) (κ0 : 0 < κ) (ck : c * κ < 1) (m0 : 0 < m) (ht : h ^ 2 * ℓ ^ 2 < thr c h κ m) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (w : E × E), (avg p (Sb c h κ m R))^[n] N2 w ≤ C * r ^ n * N2 w := by
  obtain ⟨u, hu⟩ : ∃ u, u = c * κ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have u1 : 0 < 1 - u := by rw [hu]; linarith
  obtain ⟨A, hA⟩ : ∃ A, A = Af c h κ m := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Bf c h κ m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = thr c h κ m - h ^ 2 * ℓ ^ 2 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have det : 0 < A - B ^ 2 := by
    have := det_eq (m := m) h0 c0 κ0
    rw [← hA, ← hB, ← hu] at this
    have l : 0 ≤ h ^ 2 * ℓ ^ 2 := by positivity
    have p1 : 0 < 1 - u ^ 2 := by nlinarith
    by_contra neg
    have : (1 - u ^ 2) * (A - B ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p1.le (not_lt.mp neg)
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = c ^ 2 * κ ^ 2 * ((h * m) ^ 2 / (1 - u) + h ^ 2 * ℓ ^ 2) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ / (2 * Q) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εQ : ε * Q = δ / 2 := by rw [hε]; field_simp
  -- the form with a small multiple of the velocity
  let Γ : E × E → ℝ := fun w => Ga c h κ m w + ε * (κ ^ 2 * ‖w.2‖ ^ 2)
  have vel : ∀ w : E × E, avg p (Sb c h κ m R) (fun w => κ ^ 2 * ‖w.2‖ ^ 2) w ≤ u * (κ ^ 2 * ‖w.2‖ ^ 2) + Q * ‖w.1‖ ^ 2 := fun w => by
    have m2 := (mean_q (h := h) (κ := κ) (m := m) N w.1 w).2
    have e : avg p (Sb c h κ m R) (fun w => κ ^ 2 * ‖w.2‖ ^ 2) w = c ^ 2 * κ ^ 2 * ∑ b, p b * ‖qb h κ m R b w‖ ^ 2 := by
      unfold avg; rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [Sb]
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    rw [e, m2]
    have y : ‖κ • w.2 - (h * m) • w.1‖ ^ 2 ≤ 1 / u * (κ ^ 2 * ‖w.2‖ ^ 2) + 1 / (1 - u) * ((h * m) ^ 2 * ‖w.1‖ ^ 2) := by
      obtain ⟨a, ha⟩ : ∃ a, a = κ • w.2 := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = (h * m) • w.1 := ⟨_, rfl⟩
      have na : κ ^ 2 * ‖w.2‖ ^ 2 = ‖a‖ ^ 2 := by rw [ha, norm_smul, mul_pow, norm_eq_abs, sq_abs]
      have nb : (h * m) ^ 2 * ‖w.1‖ ^ 2 = ‖b‖ ^ 2 := by rw [hb, norm_smul, mul_pow ‖h * m‖, norm_eq_abs, sq_abs]
      rw [na, nb, ← ha, ← hb]
      have t : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
      have s : (‖a‖ + ‖b‖) ^ 2 ≤ 1 / u * ‖a‖ ^ 2 + 1 / (1 - u) * ‖b‖ ^ 2 := by
        have : 1 / u * ‖a‖ ^ 2 + 1 / (1 - u) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 = ((1 - u) * ‖a‖ - u * ‖b‖) ^ 2 / (u * (1 - u)) := by
          field_simp; ring
        have : 0 ≤ ((1 - u) * ‖a‖ - u * ‖b‖) ^ 2 / (u * (1 - u)) := by positivity
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans s
    calc _ ≤ c ^ 2 * κ ^ 2 * (1 / u * (κ ^ 2 * ‖w.2‖ ^ 2) + 1 / (1 - u) * ((h * m) ^ 2 * ‖w.1‖ ^ 2) + h ^ 2 * ℓ ^ 2 * ‖w.1‖ ^ 2) := by gcongr
      _ = _ := by rw [hQ, hu]; field_simp; ring
  have dec : ∀ w : E × E, avg p (Sb c h κ m R) Γ w ≤ Γ w - (δ / 2 * ‖w.1‖ ^ 2 + ε * (1 - u) * κ ^ 2 * ‖w.2‖ ^ 2) := fun w => by
    have e : avg p (Sb c h κ m R) Γ w = avg p (Sb c h κ m R) (Ga c h κ m) w + ε * avg p (Sb c h κ m R) (fun w => κ ^ 2 * ‖w.2‖ ^ 2) w := by
      unfold avg; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
    have v := mul_le_mul_of_nonneg_left (vel w) ε0.le
    rw [e, step N h0 c0 κ0]
    have x : ε * (u * (κ ^ 2 * ‖w.2‖ ^ 2) + Q * ‖w.1‖ ^ 2) = ε * u * κ ^ 2 * ‖w.2‖ ^ 2 + δ / 2 * ‖w.1‖ ^ 2 := by rw [← εQ]; ring
    have x2 : (h ^ 2 * ℓ ^ 2 - thr c h κ m) * ‖w.1‖ ^ 2 = -(δ * ‖w.1‖ ^ 2) := by rw [hδ]; ring
    have x3 : Γ w = Ga c h κ m w + ε * (κ ^ 2 * ‖w.2‖ ^ 2) := rfl
    rw [x3, x2]; linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = min (δ / 2) (ε * (1 - u) * κ ^ 2) := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; positivity
  obtain ⟨C₁, hC⟩ : ∃ C₁, C₁ = |A| + |B * κ| + κ ^ 2 + ε * κ ^ 2 + ω := ⟨_, rfl⟩
  have C0 : 0 < C₁ := by rw [hC]; positivity
  have top : ∀ w, Γ w ≤ C₁ * N2 w := fun w => by
    have a := Ga_le (c := c) (h := h) (κ := κ) (m := m) w
    rw [← hA, ← hB] at a
    have b : ‖w.2‖ ^ 2 ≤ N2 w := by unfold N2; nlinarith [sq_nonneg ‖w.1‖]
    have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ ε * κ ^ 2 by positivity)
    have n0 := mul_nonneg ω0.le (N2_nonneg w)
    have x3 : Γ w = Ga c h κ m w + ε * (κ ^ 2 * ‖w.2‖ ^ 2) := rfl
    rw [x3, hC]; linarith
  -- the form is positive definite
  obtain ⟨g, g0, hg⟩ : ∃ g : ℝ, 0 < g ∧ ∀ w : E × E, g * N2 w ≤ Γ w := by
    refine ⟨min (A - B ^ 2) (ε * κ ^ 2) , by positivity, fun w => ?_⟩
    have s : Ga c h κ m w = ‖B • w.1 + κ • w.2‖ ^ 2 + (A - B ^ 2) * ‖w.1‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs,
        sq_abs, Ga, ← hA, ← hB]; ring
    have x3 : Γ w = Ga c h κ m w + ε * (κ ^ 2 * ‖w.2‖ ^ 2) := rfl
    have a1 := mul_le_mul_of_nonneg_right (min_le_left (A - B ^ 2) (ε * κ ^ 2)) (sq_nonneg ‖w.1‖)
    have a2 := mul_le_mul_of_nonneg_right (min_le_right (A - B ^ 2) (ε * κ ^ 2)) (sq_nonneg ‖w.2‖)
    have a3 := sq_nonneg ‖B • w.1 + κ • w.2‖
    rw [x3, s]; unfold N2; linarith
  have r0 : 0 ≤ 1 - ω / C₁ := by
    rw [sub_nonneg, div_le_one C0, hC]
    have : 0 ≤ |A| + |B * κ| + κ ^ 2 + ε * κ ^ 2 := by positivity
    linarith
  have con : ∀ w, avg p (Sb c h κ m R) Γ w ≤ (1 - ω / C₁) * Γ w := fun w => by
    have a1 := mul_le_mul_of_nonneg_right (min_le_left (δ / 2) (ε * (1 - u) * κ ^ 2)) (sq_nonneg ‖w.1‖)
    have a2 := mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (ε * (1 - u) * κ ^ 2)) (sq_nonneg ‖w.2‖)
    rw [← hω] at a1 a2
    have b := mul_le_mul_of_nonneg_left (top w) (show 0 ≤ ω / C₁ by positivity)
    have e : ω / C₁ * (C₁ * N2 w) = ω * ‖w.1‖ ^ 2 + ω * ‖w.2‖ ^ 2 := by unfold N2; field_simp
    have := dec w
    linarith
  have it : ∀ (n : ℕ) (w : E × E), (avg p (Sb c h κ m R))^[n] Γ w ≤ (1 - ω / C₁) ^ n * Γ w := fun n => by
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply]
      refine (iter_mono N _ con n w).trans ?_
      rw [iter_smul, pow_succ]
      calc _ ≤ (1 - ω / C₁) * ((1 - ω / C₁) ^ n * Γ w) := mul_le_mul_of_nonneg_left (ih w) r0
        _ = _ := by ring
  refine ⟨C₁ / g, 1 - ω / C₁, by positivity, r0, by have : 0 < ω / C₁ := by positivity
                                                    linarith, fun n w => ?_⟩
  have a := iter_mono N (Sb c h κ m R) hg n w
  rw [iter_smul] at a
  have b := (a.trans (it n w)).trans (mul_le_mul_of_nonneg_left (top w) (pow_nonneg r0 n))
  calc _ = 1 / g * (g * (avg p (Sb c h κ m R))^[n] N2 w) := by field_simp
    _ ≤ 1 / g * ((1 - ω / C₁) ^ n * (C₁ * N2 w)) := by gcongr
    _ = _ := by ring

end linear

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β} [IsProbabilityMeasure ν]
  {R : β → E →L[ℝ] E} {g : β → E} {c σ h κ m ℓ : ℝ}

/-- The differences of the midpoints and of the velocities. -/
noncomputable def df (h : ℝ) (p : (E × E) × (E × E)) : E × E := (mid h p.1 - mid h p.2, p.1.2 - p.2.2)

/-- One step of the chain on the Gaussian target of curvature `m` with the noise `R_b x + g_b` and the damping `κ`. -/
noncomputable abbrev Fl (R : β → E →L[ℝ] E) (g : β → E) (h c σ κ m : ℝ) : (E × E) × (β × E) → E × E :=
  Fs (fun x => -(m • x)) (fun b x => R b x + g b) (fun _ _ => κ • ContinuousLinearMap.id ℝ E) h c σ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem df_step (p : (E × E) × (E × E)) (b : β) (ζ : E) : df h (twin (Fl R g h c σ κ m) (p, (b, ζ))) = Sb c h κ m R b (df h p) := by
  have e : vk (fun x => -(m • x)) (fun b x => R b x + g b) (fun _ _ => κ • ContinuousLinearMap.id ℝ E) h b (mid h p.1) p.1.2 -
      vk (fun x => -(m • x)) (fun b x => R b x + g b) (fun _ _ => κ • ContinuousLinearMap.id ℝ E) h b (mid h p.2) p.2.2 =
      qb h κ m R b (df h p) := by
    simp only [vk, qb, df, map_sub]
    change κ • p.1.2 + _ - (κ • p.2.2 + _) = _
    module
  unfold df twin
  rw [Fs_mid, Fs_mid, Fs_vel, Fs_vel]
  refine Prod.ext ?_ ?_
  · change _ = (df h p).1 + (h * (1 + c) / 2) • qb h κ m R b (df h p)
    rw [← e]; simp only [df]; module
  · change _ = c • qb h κ m R b (df h p)
    rw [← e]; module

/-- The mean square distance after `k` steps of two copies with the same randomness. -/
theorem mean_dist (k : ℕ) (p : (E × E) × (E × E)) :
    ∫⁻ q, ENNReal.ofReal (N2 (df h q)) ∂(rk (ν.prod (stdGaussian E)) (twin (Fl R g h c σ κ m)) ^ k) p =
      ENNReal.ofReal ((avg (fun b => ν.real {b}) (Sb c h κ m R))^[k] N2 (df h p)) := by
  have cs : Continuous fun x : E => -(m • x) := by fun_prop
  have cn : ∀ b, Continuous fun x : E => R b x + g b := fun b => by fun_prop
  have cK : ∀ _b : β, Continuous fun _ : E => κ • ContinuousLinearMap.id ℝ E := fun _ => continuous_const
  have cd : Continuous (df h : (E × E) × (E × E) → E × E) := by unfold df mid; fun_prop
  have cS : ∀ b, Continuous (Sb c h κ m R b) := fun b => by unfold Sb qb; fun_prop
  have cN : Continuous (N2 : E × E → ℝ) := by unfold N2; fun_prop
  have reg : ∀ k, Continuous ((avg (fun b => ν.real {b}) (Sb c h κ m R))^[k] N2) ∧ ∀ w, 0 ≤ (avg (fun b => ν.real {b}) (Sb c h κ m R))^[k] N2 w := by
    intro k
    induction k with
    | zero => exact ⟨cN, N2_nonneg⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨continuous_finsetSum _ fun b _ => continuous_const.mul (ih.1.comp (cS b)),
        fun w => sum_nonneg fun b _ => mul_nonneg measureReal_nonneg (ih.2 _)⟩
  have m1 : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal (N2 (df h q)) := (cN.comp cd).measurable.ennreal_ofReal
  induction k generalizing p with
  | zero => rw [lint_pow_zero _ m1]; rfl
  | succ k ih =>
    rw [lint_pow_succ _ _ m1]
    simp only [ih]
    have := lint_twin (h := h) (c := c) (σ := σ) (ν := ν) cs cn cK (f := fun q => ENNReal.ofReal ((avg (fun b => ν.real {b}) (Sb c h κ m R))^[k] N2 (df h q)))
      ((reg k).1.comp cd).measurable.ennreal_ofReal p
    rw [this]
    simp only [df_step, lintegral_const, measure_univ, mul_one]
    rw [Function.iterate_succ_apply', avg, ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg measureReal_nonneg ((reg k).2 _)]
    refine sum_congr rfl fun b _ => ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]

/-- **The exact condition.** The mean square distance of two copies with the same randomness decreases geometrically if and only if
`h² ℓ²` is below the threshold. The additive part `g` of the noise has no influence. -/
theorem threshold [Nontrivial E] (N : Lin (fun b => ν.real {b}) R ℓ) (h0 : 0 < h) (c0 : 0 < c) (κ0 : 0 < κ) (ck : c * κ < 1) (m0 : 0 < m) :
    (∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (k : ℕ) (p : (E × E) × (E × E)),
      ∫⁻ q, ENNReal.ofReal (N2 (df h q)) ∂(rk (ν.prod (stdGaussian E)) (twin (Fl R g h c σ κ m)) ^ k) p ≤
        ENNReal.ofReal (C * r ^ k * N2 (df h p))) ↔ h ^ 2 * ℓ ^ 2 < thr c h κ m := by
  constructor
  · rintro ⟨C, r, C0, r0, r1, H⟩
    by_contra bad
    obtain ⟨f, hf⟩ := exists_ne (0 : E)
    obtain ⟨A, hA⟩ : ∃ A, A = |Af c h κ m| + |Bf c h κ m * κ| + κ ^ 2 := ⟨_, rfl⟩
    have A0 : 0 ≤ A := by rw [hA]; positivity
    let q : (E × E) × (E × E) := ((-((h / 2) • f), f), (0, 0))
    have dq : df h q = (0, f) := by simp [df, q, mid]
    have b : ∀ k : ℕ, κ ^ 2 * ‖f‖ ^ 2 ≤ A * (C * r ^ k * N2 ((0 : E), f)) := fun k => by
      have a := above (R := R) N h0 c0 κ0 (not_lt.mp bad) k f
      have e := H k q
      rw [mean_dist, dq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (N2_nonneg _))] at e
      rw [← hA] at a
      exact a.trans (mul_le_mul_of_nonneg_left e A0)
    have lim : Filter.Tendsto (fun k : ℕ => A * (C * r ^ k * N2 ((0 : E), f))) Filter.atTop (nhds (A * (C * 0 * N2 ((0 : E), f)))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul C).mul_const _).const_mul A
    have := ge_of_tendsto' lim b
    have f0 : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have : 0 < κ ^ 2 * ‖f‖ ^ 2 := by positivity
    simp at *
    linarith
  · intro ht
    obtain ⟨C, r, C0, r0, r1, H⟩ := below (R := R) N h0 c0 κ0 ck m0 ht
    refine ⟨C, r, C0, r0, r1, fun k p => ?_⟩
    rw [mean_dist]
    exact ENNReal.ofReal_le_ofReal (H k _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two batches with the noise `± ℓ x` satisfy the assumptions. -/
theorem pm (ℓ : ℝ) : Lin (fun _ : Bool => (1 / 2 : ℝ)) (fun b => (if b then ℓ else -ℓ) • ContinuousLinearMap.id ℝ E) ℓ where
  p0 := fun _ => by norm_num
  p1 := by simp
  mean := fun d => by
    rw [Fintype.sum_bool]
    change (1 / 2 : ℝ) • (ℓ • d) + (1 / 2 : ℝ) • ((-ℓ) • d) = 0
    module
  sq := fun d => by
    rw [Fintype.sum_bool]
    change (1 / 2 : ℝ) * ‖ℓ • d‖ ^ 2 + (1 / 2 : ℝ) * ‖(-ℓ) • d‖ ^ 2 = _
    rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, abs_neg, sq_abs]; ring

/-- Without damping the threshold is `m (4 - m h²) (1 - c) / (1 + c)`, and `(1 - c) / (1 + c) = tanh (γ h / 2)`. -/
theorem thr_one (c0 : 0 < c) : thr c h 1 m = m * (4 - m * h ^ 2) * ((1 - c) / (1 + c)) := by
  have : 0 < 1 + c := by linarith
  unfold thr; rw [mul_one]; field_simp

end chain

end RTS.RateThreshold
