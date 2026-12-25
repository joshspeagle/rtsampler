import RTS.Directional.NoiseLimit.SecondMomentLimit

/-!
# A quadratic form that contracts at every friction (paper: `prop:gauss-rate`)

`DampCov.Op` is one step of the damped mini-batch chain on functions of the coefficients `z = (u, b)` of a linear function of the state `(x, v)`.
The comparison form `Gs` loses nothing in the direction of the positions. The cross form `Cr` changes by an exact amount (`cross`), and
`Gt = Gs + 0.8 (1 - c) / h * Cr` loses the fraction `rg` in every step (`contract`). The bounds `lower`, `upper` and `start` compare `Gt` with `Gs`.
No condition on the size of the noise is needed.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.GsrForm

open DampCov DampLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {h c s q α m : ℝ}

/-- `(x + y)² ≤ (a + a') (c + c')` when `x² ≤ a c` and `y² ≤ a' c'`. -/
theorem add_sq_le_of_sq {x y a a' c c' : ℝ} (hx : x ^ 2 ≤ a * c) (hy : y ^ 2 ≤ a' * c') (a0 : 0 ≤ a) (c0 : 0 ≤ c) (b0 : 0 ≤ a') (d0 : 0 ≤ c') :
    (x + y) ^ 2 ≤ (a + a') * (c + c') := by
  have k : 2 * (x * y) ≤ a * c' + a' * c := by
    have : (2 * (x * y)) ^ 2 ≤ (a * c' + a' * c) ^ 2 := by
      calc (2 * (x * y)) ^ 2 = 4 * (x ^ 2 * y ^ 2) := by ring
        _ ≤ 4 * (a * c * (a' * c')) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (a * c' - a' * c)]
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  nlinarith

/-- The cross form of position and velocity. -/
noncomputable def Cr (A J : E →L[ℝ] E) (h c : ℝ) (z : E × E) : ℝ :=
  1 / (2 * h) * ⟪J z.1, J z.1 - c • A (J z.1)⟫ - c * ⟪J z.1, z.2 - (h / 2) • z.1⟫

/-- The change of the cross form in one step is exact. -/
theorem cross (S : Step p K A H J V h c s q) (z : E × E) : Op p K H h c (Cr A J h c) z =
    Cr A J h c z - h * (1 + c) / 2 * ⟪z.1, J z.1⟫ + h / 2 * ⟪ee h c z, ee h c z + c • A (ee h c z)⟫ := by
  obtain ⟨u, b⟩ := z
  obtain ⟨e, he⟩ : ∃ e, e = ee h c (u, b) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = J u := ⟨_, rfl⟩
  have h0 := S.h0.ne'
  have ju : J (u - h • H e) = a - h • e := by rw [map_sub, _root_.map_smul, S.JH, ha]
  have k : ∀ i, Cr A J h c (T H h c (K i) (u, b)) = 1 / (2 * h) * ⟪a - h • e, a - h • e - c • A (a - h • e)⟫ - c * ⟪a - h • e, K i e⟫ := fun i => by
    have e1 : (h / 2) • u + K i e - (h ^ 2 / 2) • H e - (h / 2) • (u - h • H e) = K i e := by module
    simp only [Cr, T, ← he]
    rw [ju, e1]
  have mn : ∑ i, p i * ⟪a - h • e, K i e⟫ = ⟪a - h • e, A e⟫ := by
    rw [← S.mean, inner_sum]; exact sum_congr rfl fun i _ => by rw [inner_smul_right]
  have m2 : ∑ i, p i * Cr A J h c (T H h c (K i) (u, b)) =
      1 / (2 * h) * ⟪a - h • e, a - h • e - c • A (a - h • e)⟫ - c * ⟪a - h • e, A e⟫ := by
    have k2 : ∀ i, p i * Cr A J h c (T H h c (K i) (u, b)) =
        p i * (1 / (2 * h) * ⟪a - h • e, a - h • e - c • A (a - h • e)⟫) - c * (p i * ⟪a - h • e, K i e⟫) := fun i => by rw [k]; ring
    simp only [k2]
    rw [sum_sub_distrib, ← sum_mul, S.p1, one_mul, ← mul_sum, mn]
  have ae : ⟪a, e⟫ = h / 2 * ⟪a, u⟫ + c * ⟪a, b⟫ := by
    rw [he, ee, inner_add_right, inner_smul_right, inner_smul_right]
  have sy : ⟪e, A a⟫ = ⟪a, A e⟫ := by rw [← S.sA, real_inner_comm]
  rw [Op, m2]
  simp only [Cr, ← he, ← ha]
  rw [real_inner_comm a u]
  simp only [map_sub, _root_.map_smul, inner_sub_left, inner_sub_right, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm a e, sy, ae]
  field_simp
  ring

/-- **What is used of a step.** `1 - α ≤ A ≤ 1` for the mean damping `A`, and `m ≤ H ≤ 0.16 / h²`. The field `chi` is the balance of the damping and its
spread, which holds for the cut damping of the algorithm. -/
structure Dat (p : B → ℝ) (K : B → E →L[ℝ] E) (A H J V : E →L[ℝ] E) (h c s q α m : ℝ) : Prop where
  st : Step p K A H J V h c s q
  chi : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)
  c0 : 0 ≤ c
  c1 : c < 1
  A1 : ∀ e, 0 ≤ ⟪e - A e, e⟫
  Aα : ∀ e, ⟪e - A e, e⟫ ≤ α * ‖e‖ ^ 2
  α0 : 0 ≤ α
  hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2
  m0 : 0 < m
  hm : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪H x, x⟫

/-- The form that contracts. -/
noncomputable def Gt (A J V : E →L[ℝ] E) (h c : ℝ) (z : E × E) : ℝ := Gs J V z + 0.8 * ((1 - c) / h) * Cr A J h c z

/-- The number that compares the diffusion time with the refresh time. -/
noncomputable def Qh (h c α m : ℝ) : ℝ := (1 - c) * (1 - c + α) / (h ^ 2 * m)

/-- **The rate.** -/
noncomputable def rg (h c α m : ℝ) : ℝ := (1 - c ^ 2) / (4.375 + 2.5 * Qh h c α m)

namespace Dat

variable (D : Dat p K A H J V h c s q α m)
include D

theorem U0 (u : E) : 0 ≤ ⟪u, J u⟫ := by have := D.st.Gs_nonneg (u, 0); simpa [Gs] using this

theorem u_le (u : E) : h ^ 2 * ‖u‖ ^ 2 ≤ 0.16 * ⟪u, J u⟫ := by
  have h2 : 0 < h ^ 2 := pow_pos D.st.h0 2
  have pos : ∀ x, 0 ≤ ⟪H x, x⟫ := fun x => (mul_nonneg D.m0.le (sq_nonneg _)).trans (D.hm x)
  have := cs (q := 0.16 / h ^ 2) D.st.sH pos (fun x => by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]; linarith [D.hH x]) (by positivity) (J u)
  rw [D.st.HJ, div_mul_eq_mul_div, le_div_iff₀ h2] at this
  linarith

theorem J_le (u : E) : m * ‖J u‖ ^ 2 ≤ ⟪u, J u⟫ := by have := D.hm (J u); rwa [D.st.HJ] at this

theorem Qh0 : 0 ≤ Qh h c α m := by
  have := D.c1; have := D.α0; have := D.m0
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem mean_form (a : E) : ⟪a, a - c • A a⟫ = (1 - c) * ‖a‖ ^ 2 + c * ⟪a - A a, a⟫ := by
  have k := D.st.sA a a
  rw [inner_sub_right, inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, k]; ring

/-- The two parts of the cross form. -/
theorem cr_eq (u b : E) : 0.8 * ((1 - c) / h) * Cr A J h c (u, b) = 0.4 * ((1 - c) / h ^ 2) * ⟪J u, J u - c • A (J u)⟫ -
    0.8 * (((1 - c) / h) * ⟪J u, c • b⟫) + 0.4 * (c * (1 - c)) * ⟪u, J u⟫ := by
  have h0 := D.st.h0.ne'
  simp only [Cr]
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪J u, J u - c • A (J u)⟫ := ⟨_, rfl⟩
  rw [← hX, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm u (J u)]
  field_simp
  ring

theorem young (u b : E) : |((1 - c) / h) * ⟪J u, c • b⟫| ≤ 1 / 2 * (((1 - c) / h) ^ 2 * ‖J u‖ ^ 2) + 1 / 2 * ‖b‖ ^ 2 := by
  have g0 : 0 ≤ (1 - c) / h := div_nonneg (by linarith [D.c1]) D.st.h0.le
  have a := abs_real_inner_le_norm (J u) (c • b)
  rw [norm_smul, norm_eq_abs, abs_of_nonneg D.c0] at a
  have b1 : c * ‖b‖ ≤ ‖b‖ := by nlinarith [norm_nonneg b, D.c1]
  rw [abs_mul, abs_of_nonneg g0]
  have k : (1 - c) / h * |⟪J u, c • b⟫| ≤ (1 - c) / h * (‖J u‖ * ‖b‖) := by
    refine mul_le_mul_of_nonneg_left (a.trans ?_) g0
    exact mul_le_mul_of_nonneg_left b1 (norm_nonneg _)
  nlinarith [sq_nonneg ((1 - c) / h * ‖J u‖ - ‖b‖)]

/-- The form is at least a part of the comparison form. -/
theorem lower (z : E × E) : ⟪z.1, J z.1⟫ + 0.6 * ⟪z.2, V z.2⟫ ≤ Gt A J V h c z := by
  obtain ⟨u, b⟩ := z
  have c1 : 0 < 1 - c := by linarith [D.c1]
  have h2 : 0 < h ^ 2 := pow_pos D.st.h0 2
  have k1 : (1 - c) * ‖J u‖ ^ 2 ≤ ⟪J u, J u - c • A (J u)⟫ := by
    rw [D.mean_form]; linarith [mul_nonneg D.c0 (D.A1 (J u))]
  have k2 : ((1 - c) / h) ^ 2 * ‖J u‖ ^ 2 ≤ (1 - c) / h ^ 2 * ⟪J u, J u - c • A (J u)⟫ := by
    calc _ = (1 - c) / h ^ 2 * ((1 - c) * ‖J u‖ ^ 2) := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k1 (by positivity)
  have k3 := (abs_le.mp (D.young u b)).2
  have k4 := mul_nonneg (mul_nonneg D.c0 c1.le) (D.U0 u)
  have k5 := D.st.V_ge b
  rw [Gt, D.cr_eq]
  simp only [Gs]
  linarith

theorem upper_aux (u b : E) : 0.4 * ((1 - c) / h ^ 2) * ⟪J u, J u - c • A (J u)⟫ ≤ 0.4 * Qh h c α m * ⟪u, J u⟫ ∧
    ((1 - c) / h) ^ 2 * ‖J u‖ ^ 2 ≤ Qh h c α m * ⟪u, J u⟫ := by
  have c1 : 0 < 1 - c := by linarith [D.c1]
  have h2 : 0 < h ^ 2 := pow_pos D.st.h0 2
  have m0 := D.m0
  have a0 := D.α0
  have n0 := sq_nonneg ‖J u‖
  have k0 : (1 - c) / h ^ 2 * ((1 - c + α) * ‖J u‖ ^ 2) ≤ Qh h c α m * ⟪u, J u⟫ := by
    have : Qh h c α m * ⟪u, J u⟫ = (1 - c) * (1 - c + α) / h ^ 2 * (⟪u, J u⟫ / m) := by unfold Qh; field_simp
    rw [this]
    have j : ‖J u‖ ^ 2 ≤ ⟪u, J u⟫ / m := by rw [le_div_iff₀ m0]; linarith [D.J_le u]
    calc _ = (1 - c) * (1 - c + α) / h ^ 2 * ‖J u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left j (by positivity)
  have k1 : ⟪J u, J u - c • A (J u)⟫ ≤ (1 - c + α) * ‖J u‖ ^ 2 := by
    rw [D.mean_form]
    have a := mul_le_mul_of_nonneg_left (D.Aα (J u)) D.c0
    have b : c * (α * ‖J u‖ ^ 2) ≤ α * ‖J u‖ ^ 2 := by nlinarith [mul_nonneg a0 n0, D.c1]
    linarith
  constructor
  · have := mul_le_mul_of_nonneg_left k1 (div_pos c1 h2).le
    linarith
  · refine le_trans ?_ k0
    calc _ = (1 - c) / h ^ 2 * ((1 - c) * ‖J u‖ ^ 2) := by rw [div_pow]; ring
      _ ≤ _ := by gcongr; linarith

theorem cc : 0.4 * (c * (1 - c)) ≤ 0.1 := by nlinarith [sq_nonneg (c - 1 / 2)]

/-- The form is at most a multiple of the comparison form. -/
theorem upper (z : E × E) : Gt A J V h c z ≤ (1.1 + 0.8 * Qh h c α m) * ⟪z.1, J z.1⟫ + 1.4 * ⟪z.2, V z.2⟫ := by
  obtain ⟨u, b⟩ := z
  obtain ⟨k1, k2⟩ := D.upper_aux u b
  have k3 := (abs_le.mp (D.young u b)).1
  have k4 := mul_le_mul_of_nonneg_right D.cc (D.U0 u)
  have k5 := D.st.V_ge b
  rw [Gt, D.cr_eq]
  simp only [Gs]
  linarith

/-- The form of a linear function of the position. -/
theorem start (w : E) : Gt A J V h c (w, 0) ≤ (1.1 + 0.4 * Qh h c α m) * ⟪w, J w⟫ := by
  obtain ⟨k1, -⟩ := D.upper_aux w 0
  have k4 := mul_le_mul_of_nonneg_right D.cc (D.U0 w)
  rw [Gt, D.cr_eq]
  simp only [Gs, smul_zero, inner_zero_right, mul_zero, inner_zero_left, map_zero, add_zero]
  linarith

theorem Gt_nonneg (z : E × E) : 0 ≤ Gt A J V h c z := by
  have := D.lower z
  have a := D.U0 z.1
  have b := (sq_nonneg _).trans (D.st.V_ge z.2)
  linarith

theorem rg_mem : 0 < rg h c α m ∧ rg h c α m < 1 := by
  have Q := D.Qh0
  have c0 := D.c0
  have c1 := D.c1
  have d : 0 < 4.375 + 2.5 * Qh h c α m := by linarith
  constructor
  · exact div_pos (by nlinarith) d
  · rw [rg, div_lt_one d]; nlinarith [sq_nonneg c]

/-- **The contraction.** -/
theorem contract (z : E × E) : Op p K H h c (Gt A J V h c) z ≤ (1 - rg h c α m) * Gt A J V h c z := by
  have S := D.st
  have c0 := D.c0
  have c1 := D.c1
  have Q := D.Qh0
  have s2 : s ^ 2 = 1 - c ^ 2 := by linarith [S.cs1]
  have sp : 0 < 1 - c ^ 2 := by nlinarith
  obtain ⟨u, b⟩ := z
  obtain ⟨e, he⟩ : ∃ e, e = ee h c (u, b) := ⟨_, rfl⟩
  -- one step of the form
  have e1 : Op p K H h c (Gt A J V h c) (u, b) = Op p K H h c (Gs J V) (u, b) + 0.8 * ((1 - c) / h) * Op p K H h c (Cr A J h c) (u, b) := by
    unfold Gt; rw [Op_add, Op_mul]
  have a1 := S.above (u, b)
  have a2 := D.chi (ee h c (u, b))
  have a3 := cross S (u, b)
  rw [← he] at a1 a2 a3
  simp only at a1 a3
  -- the size of the kick direction
  have n1 : ⟪e, e + c • A e⟫ ≤ (1 + c) * ‖e‖ ^ 2 := by
    have k := D.A1 e
    rw [inner_sub_left, real_inner_self_eq_norm_sq, S.sA] at k
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; nlinarith
  have n2 : ‖e‖ ^ 2 ≤ 0.2 * ⟪u, J u⟫ + 1.25 * ‖b‖ ^ 2 := by
    have k : ‖e‖ ≤ h / 2 * ‖u‖ + ‖b‖ := by
      rw [he, ee]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_pos (half_pos S.h0), abs_of_nonneg c0]
      nlinarith [norm_nonneg b]
    have k2 := D.u_le u
    have k3 : ‖e‖ ^ 2 ≤ (h / 2 * ‖u‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k 2
    nlinarith [sq_nonneg (h * ‖u‖ - 1 / 2 * ‖b‖)]
  have hh := S.h0
  have w : 0.8 * ((1 - c) / h) * (h * (1 + c) / 2) = 0.4 * (1 - c ^ 2) := by field_simp; ring
  have w2 : 0.8 * ((1 - c) / h) * (h / 2) = 0.4 * (1 - c) := by field_simp; ring
  have P := S.V_ge b
  have U := D.U0 u
  have step : Op p K H h c (Gt A J V h c) (u, b) ≤ Gt A J V h c (u, b) - 0.32 * (1 - c ^ 2) * Gs J V (u, b) := by
    have k1 : 0.8 * ((1 - c) / h) * Op p K H h c (Cr A J h c) (u, b) = 0.8 * ((1 - c) / h) * Cr A J h c (u, b) -
        0.4 * (1 - c ^ 2) * ⟪u, J u⟫ + 0.4 * (1 - c) * ⟪e, e + c • A e⟫ := by rw [a3, ← w, ← w2]; ring
    have k2 : 0.4 * (1 - c) * ⟪e, e + c • A e⟫ ≤ 0.4 * (1 - c ^ 2) * (0.2 * ⟪u, J u⟫ + 1.25 * ‖b‖ ^ 2) := by
      calc _ ≤ 0.4 * (1 - c) * ((1 + c) * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left n1 (by linarith)
        _ = 0.4 * (1 - c ^ 2) * ‖e‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left n2 (by linarith)
    have k3 := mul_le_mul_of_nonneg_left P sp.le
    have k4 := mul_nonneg sp.le ((sq_nonneg _).trans P)
    rw [e1, k1, Gt]
    rw [s2] at a1
    simp only [Gs] at a1 ⊢
    linarith
  -- compare with the form itself
  have up := D.upper (u, b)
  have d : 0 < 4.375 + 2.5 * Qh h c α m := by linarith
  have k : rg h c α m * Gt A J V h c (u, b) ≤ 0.32 * (1 - c ^ 2) * Gs J V (u, b) := by
    rw [rg, div_mul_eq_mul_div, div_le_iff₀ d]
    have b0 := (sq_nonneg _).trans P
    have : Gt A J V h c (u, b) ≤ (1.4 + 0.8 * Qh h c α m) * Gs J V (u, b) := by
      simp only [Gs] at up ⊢
      linarith [mul_nonneg Q b0]
    calc _ ≤ (1 - c ^ 2) * ((1.4 + 0.8 * Qh h c α m) * Gs J V (u, b)) := mul_le_mul_of_nonneg_left this sp.le
      _ = _ := by ring
  linarith

/-- A state seen by linear functions. -/
theorem probe (z : E × E) (x v : E) : (⟪z.1, x⟫ + ⟪z.2, v⟫) ^ 2 ≤ (⟪H x, x⟫ + 5 / 3 * ‖v‖ ^ 2) * Gt A J V h c z := by
  obtain ⟨u, b⟩ := z
  have low := D.lower (u, b)
  have P := D.st.V_ge b
  have U := D.U0 u
  have X : 0 ≤ ⟪H x, x⟫ := (mul_nonneg D.m0.le (sq_nonneg _)).trans (D.hm x)
  simp only at low ⊢
  have k1 : ⟪u, x⟫ ^ 2 ≤ ⟪u, J u⟫ * ⟪H x, x⟫ := by
    -- Cauchy-Schwarz for the form of `H` at `J u` and `x`
    have q0 : ∀ t : ℝ, 0 ≤ ⟪H x, x⟫ * (t * t) + 2 * ⟪u, x⟫ * t + ⟪u, J u⟫ := fun t => by
      have := (mul_nonneg D.m0.le (sq_nonneg _)).trans (D.hm (J u + t • x))
      rw [map_add, _root_.map_smul, D.st.HJ, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, D.st.sH x (J u), D.st.HJ] at this
      simp only [RCLike.conj_to_real] at this
      rw [real_inner_comm u x] at this
      linarith
    have := discrim_le_zero q0
    rw [discrim] at this
    nlinarith
  have k2 : ⟪b, v⟫ ^ 2 ≤ ‖b‖ ^ 2 * ‖v‖ ^ 2 := by
    have := abs_real_inner_le_norm b v
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have v0 := sq_nonneg ‖v‖
  have k3 : ⟪b, v⟫ ^ 2 ≤ 0.6 * ⟪b, V b⟫ * (5 / 3 * ‖v‖ ^ 2) := by
    calc _ ≤ ‖b‖ ^ 2 * ‖v‖ ^ 2 := k2
      _ ≤ ⟪b, V b⟫ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right P v0
      _ = _ := by ring
  have b0 := (sq_nonneg _).trans P
  have tot : (⟪u, x⟫ + ⟪b, v⟫) ^ 2 ≤ (⟪H x, x⟫ + 5 / 3 * ‖v‖ ^ 2) * (⟪u, J u⟫ + 0.6 * ⟪b, V b⟫) := by
    -- `(√(a c) + √(b d))² ≤ (a + b) (c + d)`
    have := add_sq_le_of_sq k1 k3 U X (by linarith : 0 ≤ 0.6 * ⟪b, V b⟫) (by linarith : 0 ≤ 5 / 3 * ‖v‖ ^ 2)
    linarith
  exact tot.trans (mul_le_mul_of_nonneg_left low (by linarith))

end Dat

end RTS.GsrForm
