import Mathlib

/-!
# A linear hierarchy and its expansion (paper: `res:VarW-limit`)

The correlators `c i j` of `LargeCorr` with total degree `k = i + j` satisfy
`c i j' = i c (i-1) (j+1) - j c (i+1) (j-1) + i ε c i (j+1)`, so level `k` is driven by level `k + 1` with
the factor `ε`. `ap ε i j` solves the same hierarchy with level `6` set to zero, and Gronwall's
inequality at each level gives the error `O(ε^(7-k))` on level `k`.
-/

open Real Set

namespace RTS.LargeHier

/-! ### Trigonometric sums with polynomial coefficients -/

/-- `Σ τ^p (a cos kτ + b sin kτ)` over the entries `(p, k, a, b)`. -/
noncomputable def ev : List (ℕ × ℕ × ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (p, k, a, b) :: l, τ => τ ^ p * (a * cos (k * τ) + b * sin (k * τ)) + ev l τ

/-- The derivative of `ev`. -/
noncomputable def dv : List (ℕ × ℕ × ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (p, k, a, b) :: l, τ => p * τ ^ (p - 1) * (a * cos (k * τ) + b * sin (k * τ)) +
      τ ^ p * (k * (b * cos (k * τ) - a * sin (k * τ))) + dv l τ

theorem ev_deriv : ∀ (l : List (ℕ × ℕ × ℝ × ℝ)) (τ : ℝ), HasDerivAt (ev l) (dv l τ) τ
  | [], τ => hasDerivAt_const τ 0
  | (p, k, a, b) :: l, τ => by
    have h : HasDerivAt (fun τ : ℝ => (k : ℝ) * τ) k τ := by simpa using (hasDerivAt_id' τ).const_mul (k : ℝ)
    have := ((hasDerivAt_pow p τ).fun_mul ((h.cos.const_mul a).fun_add (h.sin.const_mul b))).fun_add (ev_deriv l τ)
    exact this.congr_deriv (by simp only [dv]; ring)

/-- The approximate correlators. Level `k = i + j` keeps the powers of `ε` below `7 - k`. -/
noncomputable def ap (e : ℝ) : ℕ → ℕ → List (ℕ × ℕ × ℝ × ℝ)
  | 1, 0 => [(0, 1, 1 - 4/9 * e ^ 2 + 551/3456 * e ^ 4, 0), (0, 2, 4/9 * e ^ 2 - 10/27 * e ^ 4, 0),
      (0, 3, 27/128 * e ^ 4, 0), (1, 1, 0, 1/6 * e ^ 2 - 13/96 * e ^ 4), (1, 2, 0, 2/9 * e ^ 4),
      (2, 1, -(1/48 * e ^ 4), 0)]
  | 0, 1 => [(0, 1, 0, -1 + 5/18 * e ^ 2 - 227/3456 * e ^ 4), (0, 2, 0, -(2/9 * e ^ 2) + 7/54 * e ^ 4),
      (0, 3, 0, -(9/128 * e ^ 4)), (1, 1, 1/6 * e ^ 2 - 3/32 * e ^ 4, 0), (1, 2, 1/9 * e ^ 4, 0),
      (2, 1, 0, 1/48 * e ^ 4)]
  | 2, 0 => [(0, 1, 4/3 * e - 3/4 * e ^ 3, 0), (0, 2, 2/3 * e, 0), (0, 3, 3/4 * e ^ 3, 0), (1, 1, 0, 1/3 * e ^ 3),
      (1, 2, 0, 1/3 * e ^ 3)]
  | 1, 1 => [(0, 1, 0, 1/3 * e - 11/48 * e ^ 3), (0, 2, 0, -(2/3 * e) + 5/6 * e ^ 3), (0, 3, 0, -(9/16 * e ^ 3)),
      (1, 1, -(1/12 * e ^ 3), 0), (1, 2, 1/3 * e ^ 3, 0)]
  | 0, 2 => [(0, 1, 2/3 * e - 7/24 * e ^ 3, 0), (0, 2, -(2/3 * e) + 2/3 * e ^ 3, 0), (0, 3, -(3/8 * e ^ 3), 0),
      (1, 1, 0, 1/6 * e ^ 3), (1, 2, 0, -(1/3 * e ^ 3))]
  | 3, 0 => [(0, 1, 3 + 23/16 * e ^ 2, 0), (0, 2, 4 * e ^ 2, 0), (0, 3, 9/16 * e ^ 2, 0), (1, 1, 0, 3/4 * e ^ 2)]
  | 2, 1 => [(0, 1, 0, -1 + 37/48 * e ^ 2), (0, 2, 0, -(2/3 * e ^ 2)), (0, 3, 0, -(9/16 * e ^ 2)),
      (1, 1, 1/4 * e ^ 2, 0)]
  | 1, 2 => [(0, 1, 1 - 37/48 * e ^ 2, 0), (0, 2, 4/3 * e ^ 2, 0), (0, 3, -(9/16 * e ^ 2), 0), (1, 1, 0, 1/4 * e ^ 2)]
  | 0, 3 => [(0, 1, 0, -3 + 25/16 * e ^ 2), (0, 2, 0, -(2 * e ^ 2)), (0, 3, 0, 9/16 * e ^ 2), (1, 1, 3/4 * e ^ 2, 0)]
  | 4, 0 => [(0, 1, 16 * e, 0), (0, 2, 4 * e, 0)]
  | 3, 1 => [(0, 1, 0, -(e)), (0, 2, 0, -(2 * e))]
  | 2, 2 => [(0, 1, 2 * e, 0)]
  | 1, 3 => [(0, 1, 0, e), (0, 2, 0, -(2 * e))]
  | 0, 4 => [(0, 1, 4 * e, 0), (0, 2, -(4 * e), 0)]
  | 5, 0 => [(0, 1, 15, 0)]
  | 4, 1 => [(0, 1, 0, -3)]
  | 3, 2 => [(0, 1, 3, 0)]
  | 2, 3 => [(0, 1, 0, -3)]
  | 1, 4 => [(0, 1, 3, 0)]
  | 0, 5 => [(0, 1, 0, -15)]
  | _, _ => []

set_option maxHeartbeats 1000000 in
/-- The approximate correlators satisfy the hierarchy with level `6` equal to zero. -/
theorem ap_hier (e τ : ℝ) {i j : ℕ} (h1 : 1 ≤ i + j) (h2 : i + j ≤ 6) :
    dv (ap e i j) τ = i * ev (ap e (i - 1) (j + 1)) τ + i * e * ev (ap e i (j + 1)) τ -
      j * ev (ap e (i + 1) (j - 1)) τ := by
  have hi : i ≤ 6 := by omega
  have hj : j ≤ 6 := by omega
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp only [ap, ev, dv, Nat.reduceSub, Nat.reduceAdd]; push_cast; ring)

/-! ### One level -/

theorem level {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) (e r : ℕ → ℝ → ℝ)
    (hd : ∀ i ≤ k, ∀ τ, HasDerivAt (e i) (i * e (i - 1) τ - ((k - i : ℕ) : ℝ) * e (i + 1) τ + r i τ) τ)
    (h0 : ∀ i ≤ k, |e i 0| ≤ a) (hr : ∀ i ≤ k, ∀ τ ∈ Icc 0 T, |r i τ| ≤ b) :
    ∀ i ≤ k, ∀ τ ∈ Icc 0 T, |e i τ| ≤ (a + b) * exp ((k + 1) * T) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Fin (k + 1) → ℝ, f = fun τ (i : Fin (k + 1)) => e i τ := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ → Fin (k + 1) → ℝ, f' = fun τ (i : Fin (k + 1)) =>
    (i : ℕ) * e (i - 1) τ - ((k - i : ℕ) : ℝ) * e (i + 1) τ + r i τ := ⟨_, rfl⟩
  have D : ∀ τ, HasDerivAt f (f' τ) τ := fun τ => by
    rw [hf, hf']; exact hasDerivAt_pi.mpr fun i => hd i (by omega) τ
  have co : ∀ i ≤ k, ∀ τ, |e i τ| ≤ ‖f τ‖ := fun i hi τ => by
    have := norm_le_pi_norm (f τ) ⟨i, by omega⟩
    rwa [hf] at this ⊢
  have K1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  intro i hi τ hτ
  have G := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (a := 0) (b := T) (δ := a)
    (K := (k : ℝ) + 1) (ε := b) (fun τ _ => (D τ).continuousAt.continuousWithinAt)
    (fun τ _ => (D τ).hasDerivWithinAt) (by
      refine (pi_norm_le_iff_of_nonneg ha).mpr fun i => ?_
      rw [hf]; exact h0 i (by omega)) (fun τ hτ => by
      have n0 := norm_nonneg (f τ)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have hi : (i : ℕ) ≤ k := by omega
      rw [hf', norm_eq_abs]
      have t1 : |((i : ℕ) : ℝ) * e (i - 1) τ| ≤ (i : ℕ) * ‖f τ‖ := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (co _ (by omega) τ) (Nat.cast_nonneg _)
      have t2 : |((k - i : ℕ) : ℝ) * e (i + 1) τ| ≤ ((k - i : ℕ) : ℝ) * ‖f τ‖ := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        rcases Nat.lt_or_ge i.1 k with h | h
        · exact mul_le_mul_of_nonneg_left (co _ (by omega) τ) (Nat.cast_nonneg _)
        · rw [Nat.sub_eq_zero_of_le h]; simp
      have t3 := hr i hi τ ⟨hτ.1, hτ.2.le⟩
      have s : ((i : ℕ) : ℝ) + ((k - i : ℕ) : ℝ) = k := by rw [← Nat.cast_add]; congr 1; omega
      have a1 := abs_add_le (((i : ℕ) : ℝ) * e (i - 1) τ - ((k - i : ℕ) : ℝ) * e (i + 1) τ) (r i τ)
      have a2 := abs_sub (((i : ℕ) : ℝ) * e (i - 1) τ) (((k - i : ℕ) : ℝ) * e (i + 1) τ)
      have : ((i : ℕ) : ℝ) * ‖f τ‖ + ((k - i : ℕ) : ℝ) * ‖f τ‖ = k * ‖f τ‖ := by rw [← add_mul, s]
      linarith) τ hτ
  refine (co i hi τ).trans (G.trans ?_)
  rw [gronwallBound_of_K_ne_0 K1.ne', sub_zero]
  have E1 : exp (((k : ℝ) + 1) * τ) ≤ exp (((k : ℝ) + 1) * T) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 K1.le)
  have E0 : 1 ≤ exp (((k : ℝ) + 1) * τ) := one_le_exp (mul_nonneg K1.le hτ.1)
  have q : b / ((k : ℝ) + 1) ≤ b := div_le_self hb (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have q0 : 0 ≤ b / ((k : ℝ) + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left E1 ha, mul_le_mul q (by linarith : exp (((k : ℝ) + 1) * τ) - 1 ≤
    exp (((k : ℝ) + 1) * T)) (by linarith) hb]

/-! ### The cascade -/

/-- The correlators, their initial values and their bounds. -/
structure Hier (ε : ℝ) (c : ℕ → ℕ → ℝ → ℝ) (mA mB : ℕ → ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 2
  d : ∀ i j τ, HasDerivAt (c i j) (i * c (i - 1) (j + 1) τ + i * ε * c i (j + 1) τ - j * c (i + 1) (j - 1) τ) τ
  z : ∀ i j, c i j 0 = mA (1 + i) * mB j
  a0 : mA 0 = 1
  b0 : mB 0 = 1
  a : ∀ i, mA (i + 1) = i * (mA (i - 1) + ε * mA i)
  b : ∀ j, mB (j + 1) = j * mB (j - 1)
  bd : ∀ i j p, 1 + i + j = 2 * p → ∀ τ, |c i j τ| ≤ 2 * mA (2 * p) + mB (2 * p)

variable {ε : ℝ} {c : ℕ → ℕ → ℝ → ℝ} {mA mB : ℕ → ℝ}

theorem Hier.mA_values (h : Hier ε c mA mB) : mA 1 = 0 ∧ mA 2 = 1 ∧ mA 3 = 2 * ε ∧ mA 4 = 3 + 6 * ε ^ 2 ∧
    mA 5 = 20 * ε + 24 * ε ^ 3 ∧ mA 6 = 15 + 130 * ε ^ 2 + 120 * ε ^ 4 ∧
    mA 7 = 210 * ε + 924 * ε ^ 3 + 720 * ε ^ 5 ∧
    mA 8 = 105 + 2380 * ε ^ 2 + 7308 * ε ^ 4 + 5040 * ε ^ 6 := by
  have a1 : mA 1 = 0 := by simpa using h.a 0
  have a2 : mA 2 = 1 := by simpa [h.a0, a1] using h.a 1
  have a3 : mA 3 = 2 * ε := by
    have := h.a 2; simp only [Nat.reduceSub, Nat.reduceAdd, a1, a2] at this; rw [this]; push_cast; ring
  have a4 : mA 4 = 3 + 6 * ε ^ 2 := by
    have := h.a 3; simp only [Nat.reduceSub, Nat.reduceAdd, a2, a3] at this; rw [this]; push_cast; ring
  have a5 : mA 5 = 20 * ε + 24 * ε ^ 3 := by
    have := h.a 4; simp only [Nat.reduceSub, Nat.reduceAdd, a3, a4] at this; rw [this]; push_cast; ring
  have a6 : mA 6 = 15 + 130 * ε ^ 2 + 120 * ε ^ 4 := by
    have := h.a 5; simp only [Nat.reduceSub, Nat.reduceAdd, a4, a5] at this; rw [this]; push_cast; ring
  have a7 : mA 7 = 210 * ε + 924 * ε ^ 3 + 720 * ε ^ 5 := by
    have := h.a 6; simp only [Nat.reduceSub, Nat.reduceAdd, a5, a6] at this; rw [this]; push_cast; ring
  have a8 : mA 8 = 105 + 2380 * ε ^ 2 + 7308 * ε ^ 4 + 5040 * ε ^ 6 := by
    have := h.a 7; simp only [Nat.reduceSub, Nat.reduceAdd, a6, a7] at this; rw [this]; push_cast; ring
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

theorem Hier.mB_values (h : Hier ε c mA mB) : mB 1 = 0 ∧ mB 2 = 1 ∧ mB 3 = 0 ∧ mB 4 = 3 ∧ mB 5 = 0 ∧
    mB 6 = 15 ∧ mB 8 = 105 := by
  have b1 : mB 1 = 0 := by simpa using h.b 0
  have b2 : mB 2 = 1 := by simpa [h.b0] using h.b 1
  have b3 : mB 3 = 0 := by simpa [b1] using h.b 2
  have b4 : mB 4 = 3 := by simpa [b2] using h.b 3
  have b5 : mB 5 = 0 := by simpa [b3] using h.b 4
  have b6 : mB 6 = 15 := by
    have := h.b 5; simp only [Nat.reduceSub, Nat.reduceAdd, b4] at this; rw [this]; norm_num
  have b8 : mB 8 = 105 := by
    have := h.b 7; simp only [Nat.reduceSub, Nat.reduceAdd, b6] at this; rw [this]; norm_num
  exact ⟨b1, b2, b3, b4, b5, b6, b8⟩

/-- The error of the approximation. -/
noncomputable def er (ε : ℝ) (c : ℕ → ℕ → ℝ → ℝ) (i j : ℕ) (τ : ℝ) : ℝ := c i j τ - ev (ap ε i j) τ

theorem Hier.down (h : Hier ε c mA mB) {k : ℕ} (k1 : 1 ≤ k) (k6 : k ≤ 6) {T A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h0 : ∀ i ≤ k, |er ε c i (k - i) 0| ≤ A * ε ^ (7 - k))
    (hk : ∀ i ≤ k + 1, ∀ τ ∈ Icc 0 T, |er ε c i (k + 1 - i) τ| ≤ C * ε ^ (6 - k)) :
    ∀ i ≤ k, ∀ τ ∈ Icc 0 T, |er ε c i (k - i) τ| ≤ ((A + k * C) * exp ((k + 1) * T)) * ε ^ (7 - k) := by
  have e0 := h.pos
  have L := level (T := T) (a := A * ε ^ (7 - k)) (b := k * C * ε ^ (7 - k)) (by positivity) (by positivity) k
    (fun i => er ε c i (k - i)) (fun i τ => i * ε * er ε c i (k + 1 - i) τ) (fun i hi τ => by
      have a := (h.d i (k - i) τ).sub (ev_deriv (ap ε i (k - i)) τ)
      rw [ap_hier ε τ (by omega) (by omega)] at a
      refine a.congr_deriv ?_
      have j1 : k - i + 1 = k + 1 - i := by omega
      simp only [er, j1]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, zero_add]
        have : k - (0 + 1) = k - 1 := by omega
        simp only [zero_add] at this
        ring
      · have j2 : k - (i - 1) = k + 1 - i := by omega
        have j3 : k - (i + 1) = k - i - 1 := by omega
        rw [j2, j3]; ring) h0 (fun i hi τ hτ => by
      have := hk i (by omega) τ hτ
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) * ε)]
      have ik : (i : ℝ) ≤ k := by exact_mod_cast hi
      have p : ε ^ (7 - k) = ε * ε ^ (6 - k) := by rw [← pow_succ']; congr 1; omega
      rw [p]
      calc (i : ℝ) * ε * |er ε c i (k + 1 - i) τ| ≤ k * ε * (C * ε ^ (6 - k)) := by gcongr
        _ = _ := by ring)
  intro i hi τ hτ
  exact (L i hi τ hτ).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
/-- The initial errors. -/
theorem Hier.init (h : Hier ε c mA mB) {k : ℕ} (k1 : 1 ≤ k) (k6 : k ≤ 6) :
    ∀ i ≤ k, |er ε c i (k - i) 0| ≤ 20000 * ε ^ (7 - k) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := h.mA_values
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := h.mB_values
  have b0 := h.b0
  have e0 := h.pos
  have e2 := h.le
  have q2 : ε ^ 2 ≤ 4 := by nlinarith
  have q4 : ε ^ 4 ≤ 16 := by nlinarith [sq_nonneg ε]
  have p1 : ε ^ 3 ≤ 4 * ε := by nlinarith
  have p2 : ε ^ 5 ≤ 16 * ε := by nlinarith
  have p3 : ε ^ 4 ≤ 4 * ε ^ 2 := by nlinarith [sq_nonneg ε]
  intro i hi
  have hi6 : i ≤ 6 := by omega
  have pp : ∀ m : ℕ, 0 ≤ ε ^ m := fun m => by positivity
  interval_cases k <;> interval_cases i <;> first
    | omega
    | (simp only [er, h.z, ap, ev, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, Nat.reduceSub,
        Nat.reduceAdd, Nat.sub_zero, Nat.sub_self]
       norm_num
       try first
         | positivity
         | nlinarith [pp 1, pp 2, pp 3, pp 4, pp 5, pp 6]
         | (rw [abs_of_pos e0]; linarith)
         | (rw [abs_le]; constructor <;> nlinarith [pp 1, pp 2, pp 3, pp 4, pp 5, pp 6]))

/-- On `[0, T]` the approximation of level `1` has the error `O(ε⁶)` and that of level `2` the error `O(ε⁵)`. -/
theorem approx (T : ℝ) : ∃ C, 0 < C ∧ ∀ (ε : ℝ) (c : ℕ → ℕ → ℝ → ℝ) (mA mB : ℕ → ℝ), Hier ε c mA mB →
    ∀ τ ∈ Icc 0 T, |er ε c 1 0 τ| ≤ C * ε ^ 6 ∧ |er ε c 0 1 τ| ≤ C * ε ^ 6 ∧ |er ε c 1 1 τ| ≤ C * ε ^ 5 := by
  obtain ⟨C7, h7⟩ : ∃ C7 : ℝ, C7 = 1000000 := ⟨_, rfl⟩
  obtain ⟨C6, h6⟩ : ∃ C6, C6 = (20000 + (6 : ℕ) * C7) * exp (((6 : ℕ) + 1) * T) := ⟨_, rfl⟩
  obtain ⟨C5, h5⟩ : ∃ C5, C5 = (20000 + (5 : ℕ) * C6) * exp (((5 : ℕ) + 1) * T) := ⟨_, rfl⟩
  obtain ⟨C4, h4⟩ : ∃ C4, C4 = (20000 + (4 : ℕ) * C5) * exp (((4 : ℕ) + 1) * T) := ⟨_, rfl⟩
  obtain ⟨C3, h3⟩ : ∃ C3, C3 = (20000 + (3 : ℕ) * C4) * exp (((3 : ℕ) + 1) * T) := ⟨_, rfl⟩
  obtain ⟨C2, h2⟩ : ∃ C2, C2 = (20000 + (2 : ℕ) * C3) * exp (((2 : ℕ) + 1) * T) := ⟨_, rfl⟩
  obtain ⟨C1, h1⟩ : ∃ C1, C1 = (20000 + (1 : ℕ) * C2) * exp (((1 : ℕ) + 1) * T) := ⟨_, rfl⟩
  have p7 : 0 < C7 := by rw [h7]; norm_num
  have p6 : 0 < C6 := by rw [h6]; positivity
  have p5 : 0 < C5 := by rw [h5]; positivity
  have p4 : 0 < C4 := by rw [h4]; positivity
  have p3 : 0 < C3 := by rw [h3]; positivity
  have p2 : 0 < C2 := by rw [h2]; positivity
  have p1 : 0 < C1 := by rw [h1]; positivity
  refine ⟨C1 + C2, by positivity, fun ε c mA mB h => ?_⟩
  have e0 := h.pos
  have e2 := h.le
  have l7 : ∀ i ≤ 6 + 1, ∀ τ ∈ Icc 0 T, |er ε c i (6 + 1 - i) τ| ≤ C7 * ε ^ (6 - 6) := fun i hi τ _ => by
    have b := h.bd i (6 + 1 - i) 4 (by omega) τ
    have z : ap ε i (6 + 1 - i) = [] := by
      have hi7 : i ≤ 7 := by omega
      interval_cases i <;> rfl
    obtain ⟨-, -, -, -, -, -, -, a8⟩ := h.mA_values
    obtain ⟨-, -, -, -, -, -, b8⟩ := h.mB_values
    simp only [Nat.reduceMul, a8, b8] at b
    rw [er, z, h7]
    simp only [ev, sub_zero, Nat.sub_self, pow_zero, mul_one]
    refine b.trans ?_
    have q2 : ε ^ 2 ≤ 4 := by nlinarith
    have q4 : ε ^ 4 ≤ 16 := by nlinarith [sq_nonneg ε]
    have q6 : ε ^ 6 ≤ 64 := by nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]
    linarith
  have l6 := h.down (k := 6) (by norm_num) le_rfl (by norm_num) p7.le (h.init (by norm_num) le_rfl) l7
  rw [← h6] at l6
  have l5 := h.down (k := 5) (by norm_num) (by norm_num) (by norm_num) p6.le (h.init (by norm_num) (by norm_num)) l6
  rw [← h5] at l5
  have l4 := h.down (k := 4) (by norm_num) (by norm_num) (by norm_num) p5.le (h.init (by norm_num) (by norm_num)) l5
  rw [← h4] at l4
  have l3 := h.down (k := 3) (by norm_num) (by norm_num) (by norm_num) p4.le (h.init (by norm_num) (by norm_num)) l4
  rw [← h3] at l3
  have l2 := h.down (k := 2) (by norm_num) (by norm_num) (by norm_num) p3.le (h.init (by norm_num) (by norm_num)) l3
  rw [← h2] at l2
  have l1 := h.down (k := 1) (by norm_num) (by norm_num) (by norm_num) p2.le (h.init (by norm_num) (by norm_num)) l2
  rw [← h1] at l1
  intro τ hτ
  refine ⟨(l1 1 le_rfl τ hτ).trans ?_, (l1 0 (by norm_num) τ hτ).trans ?_, (l2 1 (by norm_num) τ hτ).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end RTS.LargeHier
