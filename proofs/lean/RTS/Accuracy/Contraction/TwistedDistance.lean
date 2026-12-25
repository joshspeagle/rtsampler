import RTS.Accuracy.Contraction.StronglyLogConcave

/-!
# The twisted distance of two coupled copies (paper: `thm:contraction`)

`d` is the difference of the midpoints of two copies and `f` the difference of their velocities. The reference damping has the
eigenbasis `e` and the eigenvalues `κ i` in `[κ₀, κ₁] ⊆ [0, 1]`. With `T = θ K (1 - c K)⁻¹` the vector `d + T f` does not change in the
mean when there is no force, and `MM = ⟨d + T f, (1 - c K)(d + T f)⟩ + 3 θ² / (1 - c κ₁) |f|²`. `form_step` is one step of this form for an
arbitrary random kick.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateForm

/-- One coordinate of the twisted distance. `k` is the damping factor and `g = 1 - c κ₁`. -/
noncomputable def mu (c θ g k x y : ℝ) : ℝ := (1 - c * k) * (x + θ * k / (1 - c * k) * y) ^ 2 + 3 * θ ^ 2 / g * y ^ 2

/-- **One step in one coordinate**, exactly. -/
theorem mu_step {c θ g k : ℝ} (h1 : 1 - c * k ≠ 0) (x y q : ℝ) :
    mu c θ g k (x + θ * (k * y + q)) (c * (k * y + q)) = mu c θ g k x y + 2 * θ * (x * q) + 2 * (θ ^ 2 / (1 - c * k)) * (k * y * q) +
      θ ^ 2 / (1 - c * k) * q ^ 2 + 3 * θ ^ 2 / g * (c ^ 2 * (k * y + q) ^ 2 - y ^ 2) := by
  have e : x + θ * (k * y + q) + θ * k / (1 - c * k) * (c * (k * y + q)) = x + θ * k / (1 - c * k) * y + θ / (1 - c * k) * q := by
    have hu : (1 - c * k)⁻¹ * (1 - c * k) = 1 := inv_mul_cancel₀ h1
    simp only [div_eq_mul_inv]
    linear_combination (-(θ * (k * y + q))) * hu
  unfold mu
  rw [e]; field_simp; ring

variable {β : Type*} [Fintype β]

/-- One step in one coordinate, averaged over the batch. -/
theorem mu_mean {c θ g k : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (k0 : 0 ≤ k) (g0 : 0 < g) (gk : g ≤ 1 - c * k) {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b)
    (p1 : ∑ b, p b = 1) (q : β → ℝ) (x y : ℝ) :
    ∑ b, p b * mu c θ g k (x + θ * (k * y + q b)) (c * (k * y + q b)) ≤ mu c θ g k x y + 2 * θ * (x * ∑ b, p b * q b) +
      8 * (θ ^ 2 / g) * (|k * y| * |∑ b, p b * q b|) + (1 + 3 * c ^ 2) * (θ ^ 2 / g) * ∑ b, p b * q b ^ 2 +
      3 * (θ ^ 2 / g) * (c ^ 2 * (k * y) ^ 2 - y ^ 2) := by
  have w0 : 0 < 1 - c * k := g0.trans_le gk
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ b, p b * q b := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ b, p b * q b ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
  have e : ∑ b, p b * mu c θ g k (x + θ * (k * y + q b)) (c * (k * y + q b)) = mu c θ g k x y + 2 * θ * (x * m) +
      2 * (θ ^ 2 / (1 - c * k)) * (k * y * m) + θ ^ 2 / (1 - c * k) * S +
      3 * θ ^ 2 / g * (c ^ 2 * ((k * y) ^ 2 + 2 * (k * y) * m + S) - y ^ 2) := by
    have j : ∀ b, p b * mu c θ g k (x + θ * (k * y + q b)) (c * (k * y + q b)) =
        p b * (mu c θ g k x y + 3 * θ ^ 2 / g * (c ^ 2 * (k * y) ^ 2 - y ^ 2)) +
        (2 * θ * x + 2 * (θ ^ 2 / (1 - c * k)) * (k * y) + 3 * θ ^ 2 / g * (c ^ 2 * (2 * (k * y)))) * (p b * q b) +
        (θ ^ 2 / (1 - c * k) + 3 * θ ^ 2 / g * c ^ 2) * (p b * q b ^ 2) := fun b => by rw [mu_step w0.ne']; ring
    simp only [j]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, p1, ← hm, ← hS]; ring
  have a1 : θ ^ 2 / (1 - c * k) ≤ θ ^ 2 / g := by gcongr
  have a0 : 0 ≤ θ ^ 2 / (1 - c * k) := by positivity
  have N0 : 0 ≤ θ ^ 2 / g := by positivity
  have c2 : c ^ 2 ≤ 1 := pow_le_one₀ c0 c1
  have b0 : 0 ≤ |k * y| * |m| := by positivity
  have b1 : k * y * m ≤ |k * y| * |m| := by rw [← abs_mul]; exact le_abs_self _
  have t1 : 2 * (θ ^ 2 / (1 - c * k)) * (k * y * m) ≤ 2 * (θ ^ 2 / g) * (|k * y| * |m|) := by
    calc _ ≤ 2 * (θ ^ 2 / (1 - c * k)) * (|k * y| * |m|) := by gcongr
      _ ≤ _ := by gcongr
  have t2 : θ ^ 2 / (1 - c * k) * S ≤ θ ^ 2 / g * S := by gcongr
  have t3 : θ ^ 2 / g * (c ^ 2 * (k * y * m)) ≤ θ ^ 2 / g * (|k * y| * |m|) := by
    refine mul_le_mul_of_nonneg_left ?_ N0
    calc _ ≤ c ^ 2 * (|k * y| * |m|) := by gcongr
      _ ≤ 1 * (|k * y| * |m|) := by gcongr
      _ = _ := one_mul _
  rw [e, ← hm, ← hS, mul_div_assoc 3]
  linarith

theorem mu_line (c θ g k x y a b t : ℝ) :
    mu c θ g k (x + a * t) (y + b * t) = mu c θ g k x y + (mu c θ g k (x + a) (y + b) - mu c θ g k x y - mu c θ g k a b) * t +
      mu c θ g k a b * t ^ 2 := by
  unfold mu
  obtain ⟨u, hu⟩ : ∃ u, u = θ * k / (1 - c * k) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 3 * θ ^ 2 / g := ⟨_, rfl⟩
  rw [← hu, ← hw]; ring

theorem mu_nonneg {c θ g k : ℝ} (g0 : 0 < g) (gk : g ≤ 1 - c * k) (x y : ℝ) : 0 ≤ mu c θ g k x y := by
  have : 0 < 1 - c * k := g0.trans_le gk
  unfold mu; positivity

theorem mu_two {c θ g k : ℝ} (g0 : 0 < g) (gk : g ≤ 1 - c * k) (x y a b : ℝ) :
    mu c θ g k (x - a) (y - b) ≤ 2 * mu c θ g k x y + 2 * mu c θ g k a b := by
  have h : 2 * mu c θ g k x y + 2 * mu c θ g k a b - mu c θ g k (x - a) (y - b) = mu c θ g k (x + a) (y + b) := by
    unfold mu
    obtain ⟨u, hu⟩ : ∃ u, u = θ * k / (1 - c * k) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 3 * θ ^ 2 / g := ⟨_, rfl⟩
    rw [← hu, ← hw]; ring
  have := mu_nonneg (θ := θ) g0 gk (x + a) (y + b)
  linarith

/-- The weight of the twist. -/
theorem twist_le {c θ g k : ℝ} (g0 : 0 < g) (gk : g ≤ 1 - c * k) (k0 : 0 ≤ k) (k1 : k ≤ 1) :
    (1 - c * k) * (θ * k / (1 - c * k)) ^ 2 ≤ θ ^ 2 / g := by
  have w0 : 0 < 1 - c * k := g0.trans_le gk
  have e : (1 - c * k) * (θ * k / (1 - c * k)) ^ 2 = θ ^ 2 * k ^ 2 / (1 - c * k) := by field_simp
  rw [e]
  have : k ^ 2 ≤ 1 := pow_le_one₀ k0 k1
  calc _ ≤ θ ^ 2 * 1 / g := by gcongr
    _ = _ := by rw [mul_one]

theorem mu_le {c θ g k κ₀ : ℝ} (c0 : 0 ≤ c) (g0 : 0 < g) (gk : g ≤ 1 - c * k) (k0 : 0 ≤ k) (k1 : k ≤ 1) (lo : κ₀ ≤ k) (x y : ℝ) :
    mu c θ g k x y ≤ 9 / 8 * (1 - c * κ₀) * x ^ 2 + 12 * (θ ^ 2 / g) * y ^ 2 := by
  have w0 : 0 < 1 - c * k := g0.trans_le gk
  have tw := mul_le_mul_of_nonneg_right (twist_le (θ := θ) g0 gk k0 k1) (sq_nonneg y)
  have ck : c * κ₀ ≤ c * k := by gcongr
  have a := mul_le_mul_of_nonneg_right (show 1 - c * k ≤ 1 - c * κ₀ by linarith) (sq_nonneg x)
  obtain ⟨u, hu⟩ : ∃ u, u = θ * k / (1 - c * k) := ⟨_, rfl⟩
  rw [mu, mul_div_assoc 3]
  rw [← hu] at tw ⊢
  have s : (1 - c * k) * (x + u * y) ^ 2 ≤ 9 / 8 * ((1 - c * k) * x ^ 2) + 9 * ((1 - c * k) * u ^ 2 * y ^ 2) := by
    have : 9 / 8 * ((1 - c * k) * x ^ 2) + 9 * ((1 - c * k) * u ^ 2 * y ^ 2) - (1 - c * k) * (x + u * y) ^ 2 =
        (1 - c * k) * (1 / 8 * (x - 8 * (u * y)) ^ 2) := by ring
    have : 0 ≤ (1 - c * k) * (1 / 8 * (x - 8 * (u * y)) ^ 2) := by positivity
    linarith
  linarith

theorem mu_vel {c θ g k : ℝ} (g0 : 0 < g) (gk : g ≤ 1 - c * k) (x y : ℝ) : 3 * (θ ^ 2 / g) * y ^ 2 ≤ mu c θ g k x y := by
  have : 0 < 1 - c * k := g0.trans_le gk
  have : 0 ≤ (1 - c * k) * (x + θ * k / (1 - c * k) * y) ^ 2 := by positivity
  rw [mu, mul_div_assoc 3]; linarith

theorem mu_pos {c θ g k : ℝ} (g0 : 0 < g) (gk : g ≤ 1 - c * k) (k0 : 0 ≤ k) (k1 : k ≤ 1) (x y : ℝ) :
    3 / 4 * g * x ^ 2 ≤ mu c θ g k x y := by
  have w0 : 0 < 1 - c * k := g0.trans_le gk
  have tw := mul_le_mul_of_nonneg_right (twist_le (θ := θ) g0 gk k0 k1) (sq_nonneg y)
  obtain ⟨u, hu⟩ : ∃ u, u = θ * k / (1 - c * k) := ⟨_, rfl⟩
  rw [mu, mul_div_assoc 3]
  rw [← hu] at tw ⊢
  have s : 3 / 4 * ((1 - c * k) * x ^ 2) ≤ (1 - c * k) * (x + u * y) ^ 2 + 3 * ((1 - c * k) * u ^ 2 * y ^ 2) := by
    have : (1 - c * k) * (x + u * y) ^ 2 + 3 * ((1 - c * k) * u ^ 2 * y ^ 2) - 3 / 4 * ((1 - c * k) * x ^ 2) =
        (1 - c * k) * (1 / 4 * (x + 4 * (u * y)) ^ 2) := by ring
    have : 0 ≤ (1 - c * k) * (1 / 4 * (x + 4 * (u * y)) ^ 2) := by positivity
    linarith
  have a := mul_le_mul_of_nonneg_right gk (sq_nonneg x)
  linarith

/-- What the refresh adds in one coordinate. -/
theorem mu_ref {c θ g k : ℝ} (c0 : 0 ≤ c) (g0 : 0 < g) (gk : g ≤ 1 - c * k) (k0 : 0 ≤ k) (k1 : k ≤ 1) (h σ : ℝ) :
    mu c θ g k (h / 2 * σ) σ ≤ σ ^ 2 * (h ^ 2 / 2 + 5 * (θ ^ 2 / g)) := by
  have w0 : 0 < 1 - c * k := g0.trans_le gk
  have tw := twist_le (θ := θ) g0 gk k0 k1
  obtain ⟨u, hu⟩ : ∃ u, u = θ * k / (1 - c * k) := ⟨_, rfl⟩
  rw [← hu] at tw
  have e1 : mu c θ g k (h / 2 * σ) σ = σ ^ 2 * ((1 - c * k) * (h / 2 + u) ^ 2 + 3 * (θ ^ 2 / g)) := by
    unfold mu; rw [← hu]; ring
  have a1 : (1 - c * k) * (h / 2 + u) ^ 2 ≤ h ^ 2 / 2 + 2 * ((1 - c * k) * u ^ 2) := by
    have : (h / 2 + u) ^ 2 ≤ 2 * (h / 2) ^ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (h / 2 - u)]
    have k' : (1 - c * k) * (2 * (h / 2) ^ 2) ≤ h ^ 2 / 2 := by nlinarith [sq_nonneg h, mul_nonneg c0 k0]
    nlinarith [mul_le_mul_of_nonneg_left this w0.le]
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  linarith

section vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

theorem pars (e : OrthonormalBasis ι ℝ E) (x y : E) : ∑ i, ⟪e i, x⟫ * ⟪e i, y⟫ = ⟪x, y⟫ := by
  rw [← e.sum_inner_mul_inner x y]; exact sum_congr rfl fun i _ => by rw [real_inner_comm x]

theorem pars_sq (e : OrthonormalBasis ι ℝ E) (x : E) : ∑ i, ⟪e i, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← pars e]; exact sum_congr rfl fun i _ => by ring

theorem pars_abs (e : OrthonormalBasis ι ℝ E) (x y : E) : ∑ i, |⟪e i, x⟫| * |⟪e i, y⟫| ≤ ‖x‖ * ‖y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ ≤ (∑ i, |⟪e i, x⟫| ^ 2) * ∑ i, |⟪e i, y⟫| ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs]; rw [pars_sq, pars_sq]; ring

/-- The reference damping, with eigenbasis `e` and factors `κ`. -/
noncomputable def Kd (e : OrthonormalBasis ι ℝ E) (κ : ι → ℝ) (x : E) : E := ∑ i, (κ i * ⟪e i, x⟫) • e i

theorem inner_Kd (e : OrthonormalBasis ι ℝ E) (κ : ι → ℝ) (x : E) (i : ι) : ⟪e i, Kd e κ x⟫ = κ i * ⟪e i, x⟫ := by
  unfold Kd; exact e.orthonormal.inner_right_fintype _ i

/-- The refresh factor `c`, the step `θ`, and the range of the damping factors. -/
structure Par (c θ κ₀ κ₁ : ℝ) (κ : ι → ℝ) : Prop where
  c0 : 0 ≤ c
  c1 : c ≤ 1
  θ0 : 0 < θ
  κ0 : 0 ≤ κ₀
  lo : ∀ i, κ₀ ≤ κ i
  hi : ∀ i, κ i ≤ κ₁
  κ1 : κ₁ ≤ 1
  gap : 0 < 1 - c * κ₁

/-- **The twisted distance** of two states whose midpoints differ by `d` and whose velocities differ by `f`. -/
noncomputable def MM (e : OrthonormalBasis ι ℝ E) (κ : ι → ℝ) (c θ κ₁ : ℝ) (d f : E) : ℝ :=
  ∑ i, mu c θ (1 - c * κ₁) (κ i) ⟪e i, d⟫ ⟪e i, f⟫

variable {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ} {c θ κ₀ κ₁ : ℝ}

theorem Par.k0 (P : Par c θ κ₀ κ₁ κ) (i : ι) : 0 ≤ κ i := P.κ0.trans (P.lo i)
theorem Par.k1 (P : Par c θ κ₀ κ₁ κ) (i : ι) : κ i ≤ 1 := (P.hi i).trans P.κ1
theorem Par.gk (P : Par c θ κ₀ κ₁ κ) (i : ι) : 1 - c * κ₁ ≤ 1 - c * κ i := by
  have := mul_le_mul_of_nonneg_left (P.hi i) P.c0; linarith

theorem MM_nonneg (P : Par c θ κ₀ κ₁ κ) (d f : E) : 0 ≤ MM e κ c θ κ₁ d f := sum_nonneg fun i _ => mu_nonneg P.gap (P.gk i) _ _

theorem MM_two (P : Par c θ κ₀ κ₁ κ) (x y a b : E) :
    MM e κ c θ κ₁ (x - a) (y - b) ≤ 2 * MM e κ c θ κ₁ x y + 2 * MM e κ c θ κ₁ a b := by
  unfold MM
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [inner_sub_right, inner_sub_right]
  exact mu_two P.gap (P.gk i) _ _ _ _

/-- An upper bound for the distance. -/
theorem MM_le (P : Par c θ κ₀ κ₁ κ) (d f : E) :
    MM e κ c θ κ₁ d f ≤ 9 / 8 * (1 - c * κ₀) * ‖d‖ ^ 2 + 12 * (θ ^ 2 / (1 - c * κ₁)) * ‖f‖ ^ 2 := by
  rw [← pars_sq e, ← pars_sq e, MM, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => mu_le P.c0 P.gap (P.gk i) (P.k0 i) (P.k1 i) (P.lo i) _ _

/-- The velocity part of the distance. -/
theorem vel_le (P : Par c θ κ₀ κ₁ κ) (d f : E) : 3 * (θ ^ 2 / (1 - c * κ₁)) * ‖f‖ ^ 2 ≤ MM e κ c θ κ₁ d f := by
  rw [← pars_sq e, MM, mul_sum]
  exact sum_le_sum fun i _ => mu_vel P.gap (P.gk i) _ _

/-- The position part of the distance. -/
theorem pos_le (P : Par c θ κ₀ κ₁ κ) (d f : E) : 3 / 4 * (1 - c * κ₁) * ‖d‖ ^ 2 ≤ MM e κ c θ κ₁ d f := by
  rw [← pars_sq e, MM, mul_sum]
  exact sum_le_sum fun i _ => mu_pos P.gap (P.gk i) (P.k0 i) (P.k1 i) _ _

/-- What the form `K` does to a vector: `⟨f, K f⟩` and `|K f|²` between the bounds that the step needs. -/
theorem Kd_facts (P : Par c θ κ₀ κ₁ κ) (f : E) :
    ‖Kd e κ f‖ ^ 2 ≤ ⟪Kd e κ f, f⟫ ∧ ⟪Kd e κ f, f⟫ - ‖Kd e κ f‖ ^ 2 ≤ ‖f‖ ^ 2 - c ^ 2 * ⟪Kd e κ f, f⟫ ∧
      (1 - c * κ₁) * ‖f‖ ^ 2 ≤ ‖f‖ ^ 2 - c ^ 2 * ⟪Kd e κ f, f⟫ ∧ ‖Kd e κ f‖ ≤ ‖f‖ ∧ ‖f - (2 : ℝ) • Kd e κ f‖ ≤ ‖f‖ := by
  have s1 : ⟪Kd e κ f, f⟫ = ∑ i, κ i * ⟪e i, f⟫ ^ 2 := by
    rw [← pars e]; exact sum_congr rfl fun i _ => by rw [inner_Kd]; ring
  have s2 : ‖Kd e κ f‖ ^ 2 = ∑ i, κ i ^ 2 * ⟪e i, f⟫ ^ 2 := by
    rw [← pars_sq e]; exact sum_congr rfl fun i _ => by rw [inner_Kd]; ring
  have s3 : ‖f‖ ^ 2 = ∑ i, ⟪e i, f⟫ ^ 2 := (pars_sq e f).symm
  have s4 : ‖f - (2 : ℝ) • Kd e κ f‖ ^ 2 = ∑ i, (1 - 2 * κ i) ^ 2 * ⟪e i, f⟫ ^ 2 := by
    rw [← pars_sq e]; exact sum_congr rfl fun i _ => by rw [inner_sub_right, inner_smul_right, inner_Kd]; ring
  have c2 : c ^ 2 ≤ c := by have := P.c0; have := P.c1; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [s1, s2]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [P.k0 i, P.k1 i]
  · rw [s1, s2, s3, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have a := P.k0 i
    have b := P.k1 i
    have : κ i - κ i ^ 2 ≤ 1 - c ^ 2 * κ i := by nlinarith [mul_nonneg (sub_nonneg.mpr (c2.trans P.c1)) a, sq_nonneg (1 - κ i)]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ⟪e i, f⟫)
    linarith
  · rw [s1, s3, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have a := P.k0 i
    have : 1 - c * κ₁ ≤ 1 - c ^ 2 * κ i := by
      have := mul_le_mul_of_nonneg_right c2 a
      have := P.gk i
      linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ⟪e i, f⟫)
    linarith
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [s2, s3]
    refine sum_le_sum fun i _ => ?_
    have : κ i ^ 2 ≤ 1 := pow_le_one₀ (P.k0 i) (P.k1 i)
    nlinarith [sq_nonneg ⟪e i, f⟫]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [s4, s3]
    refine sum_le_sum fun i _ => ?_
    have : (1 - 2 * κ i) ^ 2 ≤ 1 := by nlinarith [P.k0 i, P.k1 i]
    nlinarith [sq_nonneg ⟪e i, f⟫]

/-- **One step of the form**, averaged over the batch, for an arbitrary random kick `μ b`. -/
theorem form_step (P : Par c θ κ₀ κ₁ κ) {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (μ : β → E) (d f : E) :
    ∑ b, p b * MM e κ c θ κ₁ (d + θ • (Kd e κ f + μ b)) (c • (Kd e κ f + μ b)) ≤
      MM e κ c θ κ₁ d f + 2 * θ * ⟪d, ∑ b, p b • μ b⟫ + 8 * (θ ^ 2 / (1 - c * κ₁)) * (‖Kd e κ f‖ * ‖∑ b, p b • μ b‖) +
        (1 + 3 * c ^ 2) * (θ ^ 2 / (1 - c * κ₁)) * ∑ b, p b * ‖μ b‖ ^ 2 + 3 * (θ ^ 2 / (1 - c * κ₁)) * (c ^ 2 * ‖Kd e κ f‖ ^ 2 - ‖f‖ ^ 2) := by
  obtain ⟨N, hN⟩ : ∃ N, N = θ ^ 2 / (1 - c * κ₁) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; have := P.gap; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ b, p b • μ b := ⟨_, rfl⟩
  have mi : ∀ i, ∑ b, p b * ⟪e i, μ b⟫ = ⟪e i, m⟫ := fun i => by
    rw [hm, inner_sum]; exact sum_congr rfl fun b _ => by rw [inner_smul_right]
  have step : ∀ b i, mu c θ (1 - c * κ₁) (κ i) ⟪e i, d + θ • (Kd e κ f + μ b)⟫ ⟪e i, c • (Kd e κ f + μ b)⟫ =
      mu c θ (1 - c * κ₁) (κ i) (⟪e i, d⟫ + θ * (κ i * ⟪e i, f⟫ + ⟪e i, μ b⟫)) (c * (κ i * ⟪e i, f⟫ + ⟪e i, μ b⟫)) := fun b i => by
    simp only [inner_add_right, inner_smul_right, inner_Kd]
  rw [← hm, ← hN]
  calc _ = ∑ i, ∑ b, p b * mu c θ (1 - c * κ₁) (κ i) (⟪e i, d⟫ + θ * (κ i * ⟪e i, f⟫ + ⟪e i, μ b⟫)) (c * (κ i * ⟪e i, f⟫ + ⟪e i, μ b⟫)) := by
        rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
        unfold MM; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [step]
    _ ≤ ∑ i, (mu c θ (1 - c * κ₁) (κ i) ⟪e i, d⟫ ⟪e i, f⟫ + 2 * θ * (⟪e i, d⟫ * ⟪e i, m⟫) + 8 * N * (|⟪e i, Kd e κ f⟫| * |⟪e i, m⟫|) +
          (1 + 3 * c ^ 2) * N * ∑ b, p b * ⟪e i, μ b⟫ ^ 2 + 3 * N * (c ^ 2 * ⟪e i, Kd e κ f⟫ ^ 2 - ⟪e i, f⟫ ^ 2)) := by
        refine sum_le_sum fun i _ => ?_
        have q := mu_mean (θ := θ) P.c0 P.c1 (P.k0 i) P.gap (P.gk i) p0 p1 (fun b => ⟪e i, μ b⟫) ⟪e i, d⟫ ⟪e i, f⟫
        simp only [mi] at q
        rw [← hN] at q
        rw [inner_Kd]
        exact q
    _ = MM e κ c θ κ₁ d f + 2 * θ * ⟪d, m⟫ + 8 * N * ∑ i, |⟪e i, Kd e κ f⟫| * |⟪e i, m⟫| + (1 + 3 * c ^ 2) * N * ∑ b, p b * ‖μ b‖ ^ 2 +
          3 * N * (c ^ 2 * ‖Kd e κ f‖ ^ 2 - ‖f‖ ^ 2) := by
        have s1 : ∑ b, p b * ‖μ b‖ ^ 2 = ∑ i, ∑ b, p b * ⟪e i, μ b⟫ ^ 2 := by
          rw [sum_comm]; exact sum_congr rfl fun b _ => by rw [← pars_sq e, mul_sum]
        rw [s1, ← pars_sq e f, ← pars_sq e (Kd e κ f), ← pars e d m, MM]
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    _ ≤ _ := by
        have := pars_abs e (Kd e κ f) m
        gcongr

end vector

end RTS.RateForm
