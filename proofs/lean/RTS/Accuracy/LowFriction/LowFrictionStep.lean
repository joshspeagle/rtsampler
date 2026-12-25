import RTS.Accuracy.LowFriction.LowFrictionForm
import RTS.Accuracy.Contraction.ChainAsRandomMap

/-!
# One step at low friction with a batch (paper: `prop:low-friction`)

`Bat` lists what is used of the damping and of the noise of a batch. Both may depend on the position. `core` is the mean square of one step
in the form `Wf` of `ExplCircle`, `pair` the version for two copies and `rest` the version for a copy and the state at rest in the mode.
-/

open Finset Real
open scoped RealInnerProductSpace

namespace RTS.ExplStep

open RateTarget RatePair ExplCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} [Fintype β]

/-- **The batch.** `A x` is one minus the mean damping at the position `x`, symmetric with eigenvalues in `[0, α]`. -/
structure Bat (p : β → ℝ) (A : E → E →L[ℝ] E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (α : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  mean : ∀ x, ∑ b, p b • n b x = 0
  bar : ∀ x v, ∑ b, p b • K b x v = v - A x v
  firm : ∀ x v, ∑ b, p b * ‖v - K b x v‖ ^ 2 ≤ ⟪A x v, v⟫
  sym : ∀ x u v, ⟪A x u, v⟫ = ⟪u, A x v⟫
  pos : ∀ x v, 0 ≤ ⟪A x v, v⟫
  top : ∀ x v, ⟪A x v, v⟫ ≤ α * ‖v‖ ^ 2
  α0 : 0 ≤ α

/-- The random part of the damping costs at most `4/3 ⟨A y, y⟩`, where `y` is the part of the step that does not come from the velocity. -/
theorem damp {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {A : E →L[ℝ] E} (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (pos : ∀ v, 0 ≤ ⟪A v, v⟫) {f : E} {k r : β → E} (bar : ∑ b, p b • k b = f - A f) (firm : ∑ b, p b * ‖f - k b‖ ^ 2 ≤ ⟪A f, f⟫)
    (θ : ℝ) (y : E) :
    ∑ b, p b * ‖y + θ • k b + θ • r b‖ ^ 2 ≤ ‖y + θ • f‖ ^ 2 + 4 / 3 * ⟪A y, y⟫ + 2 * θ * ⟪y + θ • f, ∑ b, p b • r b⟫ +
      5 * θ ^ 2 * ∑ b, p b * ‖r b‖ ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = y + θ • f := ⟨_, rfl⟩
  have one : ∀ b, p b * ‖y + θ • k b + θ • r b‖ ^ 2 ≤ p b * ‖u‖ ^ 2 - 2 * θ * (⟪u, p b • f⟫ - ⟪u, p b • k b⟫) + 2 * θ * ⟪u, p b • r b⟫ +
      5 / 4 * θ ^ 2 * (p b * ‖f - k b‖ ^ 2) + 5 * θ ^ 2 * (p b * ‖r b‖ ^ 2) := fun b => by
    obtain ⟨a, ha⟩ : ∃ a, a = f - k b := ⟨_, rfl⟩
    have e : y + θ • k b + θ • r b = u - θ • (a - r b) := by rw [hu, ha]; module
    have e2 : ‖u - θ • (a - r b)‖ ^ 2 = ‖u‖ ^ 2 - 2 * θ * (⟪u, a⟫ - ⟪u, r b⟫) + θ ^ 2 * ‖a - r b‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_smul_right, inner_sub_right]; ring
    have e3 : ‖a - r b‖ ^ 2 ≤ 5 / 4 * ‖a‖ ^ 2 + 5 * ‖r b‖ ^ 2 := by
      have := sq_nonneg ‖(1 / 2 : ℝ) • a + (2 : ℝ) • r b‖
      have e4 : ‖(1 / 2 : ℝ) • a + (2 : ℝ) • r b‖ ^ 2 = 1 / 4 * ‖a‖ ^ 2 + 2 * ⟪a, r b⟫ + 4 * ‖r b‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right]; ring
      rw [norm_sub_sq_real]; linarith
    have e5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (sq_nonneg θ)) (p0 b)
    have e6 : ⟪u, a⟫ = ⟪u, f⟫ - ⟪u, k b⟫ := by rw [ha, inner_sub_right]
    rw [e, e2, ← ha, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, e6]
    linarith
  refine (sum_le_sum fun b _ => one b).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, p1, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_sub_distrib, ← inner_sum, ← inner_sum, ← inner_sum, bar, ← sum_smul, p1, one_smul, ← hu, ← inner_sub_right, sub_sub_cancel]
  have q := pos ((3 / 4 * θ) • f + y)
  have q2 : ⟪A ((3 / 4 * θ) • f + y), (3 / 4 * θ) • f + y⟫ = (3 / 4 * θ) ^ 2 * ⟪A f, f⟫ + 3 / 2 * θ * ⟪y, A f⟫ + ⟪A y, y⟫ := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, sym y f, real_inner_comm (A f) y]; ring
  rw [q2] at q
  have u2 : ⟪u, A f⟫ = ⟪y, A f⟫ + θ * ⟪A f, f⟫ := by rw [hu, inner_add_left, real_inner_smul_left, real_inner_comm f (A f)]
  have fm := mul_le_mul_of_nonneg_left firm (show 0 ≤ 5 / 4 * θ ^ 2 by positivity)
  rw [u2]
  linarith

theorem Wf_sq (b c : ℝ) (d p : E) : Wf b c d p = ‖d - b • p‖ ^ 2 + (c - b ^ 2) * ‖p‖ ^ 2 := by
  unfold Wf
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm d p]; ring

/-- What the step needs from the numbers. The first condition is the contraction with exact gradients. -/
structure Num (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b c h r m M : ℝ) : Prop where
  c0 : 0 < c
  c1 : c ≤ 1
  h0 : 0 < h
  m0 : 0 < m
  mM : m ≤ M
  b0 : 0 ≤ b
  b1 : b * (1 + c) ≤ 2 * c
  bc : b ^ 2 < c
  eM : h ^ 2 * (1 + c) / 2 * M ≤ 2 * (1 - b)
  con : ∀ d a p : E, 0 ≤ ⟪a - m • d, M • d - a⟫ →
    Wf b c ((1 + c) • d - c • p - (h ^ 2 * (1 + c) / 2) • a) d ≤ r * Wf b c d p

/-- **The mean square of one step.** `u` is the new midpoint without damping and noise, minus `b d`. -/
theorem core {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {A : E →L[ℝ] E} (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (pos : ∀ v, 0 ≤ ⟪A v, v⟫) {α : ℝ} (α0 : 0 ≤ α) (top : ∀ v, ⟪A v, v⟫ ≤ α * ‖v‖ ^ 2) {f d a : E} {k r : β → E}
    (bar : ∑ b, p b • k b = f - A f) (firm : ∑ b, p b * ‖f - k b‖ ^ 2 ≤ ⟪A f, f⟫) {b c h r₀ m M : ℝ} (H : Num E b c h r₀ m M)
    (T : 0 ≤ ⟪a - m • d, M • d - a⟫) :
    ∑ i, p i * Wf b c (d + (h * (1 + c) / 2) • (k i + r i - h • a)) d ≤
      (r₀ + 4 / 3 * α) * Wf b c d (d - (h * (1 + c) / 2 / c) • f) +
        2 * (h * (1 + c) / 2) * ⟪(1 - b) • d + (h * (1 + c) / 2) • f - (h ^ 2 * (1 + c) / 2) • a, ∑ i, p i • r i⟫ +
        5 * (h * (1 + c) / 2) ^ 2 * ∑ i, p i * ‖r i‖ ^ 2 := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = h * (1 + c) / 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = h ^ 2 * (1 + c) / 2 := ⟨_, rfl⟩
  have eθ : θ * h = e := by rw [hθ, he]; ring
  have c0 := H.c0
  have e0 : 0 < e := by rw [he]; have := H.h0; positivity
  have M0 : 0 < M := H.m0.trans_le H.mM
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - b) • d - e • a := ⟨_, rfl⟩
  have dm := damp p0 p1 sym pos bar firm (r := r) θ y
  have co := H.con d a (d - (θ / c) • f) T
  have sh : (1 + c) • d - c • (d - (θ / c) • f) - e • a - b • d = y + θ • f := by
    rw [hy]; match_scalars <;> field_simp <;> ring
  rw [← he, Wf_sq b c ((1 + c) • d - c • (d - (θ / c) • f) - e • a) d, sh] at co
  rw [← hθ, ← he]
  have ex : ∀ i, p i * Wf b c (d + θ • (k i + r i - h • a)) d = p i * ‖y + θ • k i + θ • r i‖ ^ 2 + p i * ((c - b ^ 2) * ‖d‖ ^ 2) := fun i => by
    have : d + θ • (k i + r i - h • a) - b • d = y + θ • k i + θ • r i := by rw [hy, ← eθ]; module
    rw [Wf_sq, this]; ring
  simp only [ex]
  rw [sum_add_distrib, ← sum_mul, p1, one_mul]
  have uy : (1 - b) • d + θ • f - e • a = y + θ • f := by rw [hy]; module
  rw [uy]
  -- the size of `y`
  have k1 : ‖y‖ ^ 2 ≤ Wf b c d (d - (θ / c) • f) := by
    have mo := two_mono H.mM T
    have cc := two_coco H.m0.le H.mM T
    have b1 : b ≤ 1 := by
      have := H.bc; have h2 := H.c1
      nlinarith
    have a0 : 0 ≤ ⟪a, d⟫ := le_trans (mul_nonneg H.m0.le (sq_nonneg _)) mo
    have e1 : ‖y‖ ^ 2 = (1 - b) ^ 2 * ‖d‖ ^ 2 - 2 * (1 - b) * e * ⟪a, d⟫ + e ^ 2 * ‖a‖ ^ 2 := by
      rw [hy, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm]; ring
    have e2 : e ^ 2 * ‖a‖ ^ 2 ≤ e ^ 2 * (M * ⟪a, d⟫) := by gcongr
    have e3 : e ^ 2 * (M * ⟪a, d⟫) ≤ 2 * (1 - b) * e * ⟪a, d⟫ := by
      have := H.eM
      rw [← he] at this
      calc _ = e * M * (e * ⟪a, d⟫) := by ring
        _ ≤ 2 * (1 - b) * (e * ⟪a, d⟫) := by gcongr
        _ = _ := by ring
    have e4 : (1 - b) ^ 2 ≤ 1 - b ^ 2 / c := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ c0]
      nlinarith [mul_le_mul_of_nonneg_left H.b1 H.b0]
    calc ‖y‖ ^ 2 ≤ (1 - b) ^ 2 * ‖d‖ ^ 2 := by rw [e1]; linarith
      _ ≤ (1 - b ^ 2 / c) * ‖d‖ ^ 2 := by gcongr
      _ ≤ _ := Wf_low c0 _ _
  have k2 := (top y).trans (mul_le_mul_of_nonneg_left k1 α0)
  linarith

end RTS.ExplStep
