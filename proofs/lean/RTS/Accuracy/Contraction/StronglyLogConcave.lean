import Mathlib

/-!
# Strongly log-concave targets (paper: `thm:contraction`)

`Tgt s m M` is what the contraction needs from the score: the increment of `-s` lies in the ball whose
diameter joins `m (x - y)` and `M (x - y)`. It holds when the Hessian of `L = -log π` lies between `m` and `M`.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.RateTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The score of a target with curvature between `m` and `M`. -/
structure Tgt (s : E → E) (m M : ℝ) : Prop where
  m0 : 0 < m
  mM : m ≤ M
  two : ∀ x y, 0 ≤ ⟪(s y - s x) - m • (x - y), M • (x - y) - (s y - s x)⟫

/-- Two vectors in the position of `Tgt`: lower bound for the inner product. -/
theorem two_mono {m M : ℝ} (h : m ≤ M) {a d : E} (t : 0 ≤ ⟪a - m • d, M • d - a⟫) : m * ‖d‖ ^ 2 ≤ ⟪a, d⟫ := by
  have e : ⟪a - m • d, M • d - a⟫ = (M - m) * (⟪a, d⟫ - m * ‖d‖ ^ 2) - ‖a - m • d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm a d]; ring
  rcases h.eq_or_lt with rfl | h
  · have : a - m • d = 0 := by
      have := sq_nonneg ‖a - m • d‖
      rw [← norm_eq_zero, ← sq_eq_zero_iff]; linarith
    rw [sub_eq_zero.mp this, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  · have := sq_nonneg ‖a - m • d‖
    have : 0 ≤ ⟪a, d⟫ - m * ‖d‖ ^ 2 := by
      by_contra q
      nlinarith [mul_pos (sub_pos.mpr h) (neg_pos.mpr (not_le.mp q))]
    linarith

/-- Upper bound for the inner product. -/
theorem two_upper {m M : ℝ} (h : m ≤ M) {a d : E} (t : 0 ≤ ⟪a - m • d, M • d - a⟫) : ⟪a, d⟫ ≤ M * ‖d‖ ^ 2 := by
  have t' : 0 ≤ ⟪(-a) - (-M) • d, (-m) • d - (-a)⟫ := by
    have : ⟪(-a) - (-M) • d, (-m) • d - (-a)⟫ = ⟪a - m • d, M • d - a⟫ := by
      rw [real_inner_comm]; congr 1 <;> module
    rwa [this]
  have := two_mono (neg_le_neg h) t'
  rw [inner_neg_left] at this; linarith

/-- Co-coercivity. -/
theorem two_coco {m M : ℝ} (m0 : 0 ≤ m) (h : m ≤ M) {a d : E} (t : 0 ≤ ⟪a - m • d, M • d - a⟫) :
    ‖a‖ ^ 2 ≤ M * ⟪a, d⟫ := by
  have u := two_upper h t
  have e : ⟪a - m • d, M • d - a⟫ = (m + M) * ⟪a, d⟫ - m * M * ‖d‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm a d]; ring
  nlinarith [mul_le_mul_of_nonneg_left u m0]

variable {s : E → E} {m M : ℝ}

theorem Tgt.M0 (T : Tgt s m M) : 0 < M := T.m0.trans_le T.mM

theorem Tgt.mono (T : Tgt s m M) (x y : E) : m * ‖x - y‖ ^ 2 ≤ ⟪s y - s x, x - y⟫ := two_mono T.mM (T.two x y)

theorem Tgt.coco (T : Tgt s m M) (x y : E) : ‖s y - s x‖ ^ 2 ≤ M * ⟪s y - s x, x - y⟫ :=
  two_coco T.m0.le T.mM (T.two x y)

theorem Tgt.lip (T : Tgt s m M) (x y : E) : ‖s y - s x‖ ≤ M * ‖x - y‖ := by
  have M0 := T.M0
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ M * ⟪s y - s x, x - y⟫ := T.coco x y
    _ ≤ M * (M * ‖x - y‖ ^ 2) := by gcongr; exact two_upper T.mM (T.two x y)
    _ = _ := by ring

theorem Tgt.cont (T : Tgt s m M) : Continuous s :=
  (LipschitzWith.of_dist_le_mul (K := ⟨M, T.M0.le⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev]; exact T.lip x y).continuous

/-- **Hessian bounds suffice.** `H x` is the Hessian of `L = -log π` at `x`. -/
theorem tgt_of_hessian {H : E → E →L[ℝ] E} (m0 : 0 < m) (mM : m ≤ M) (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    (sym : ∀ x u v, ⟪H x u, v⟫ = ⟪u, H x v⟫) (lo : ∀ x v, m * ‖v‖ ^ 2 ≤ ⟪H x v, v⟫)
    (hi : ∀ x v, ⟪H x v, v⟫ ≤ M * ‖v‖ ^ 2) : Tgt s m M := by
  refine ⟨m0, mM, fun x y => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x - y := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = s y - s x := ⟨_, rfl⟩
  rw [← hd, ← ha]
  -- the bound with a free parameter
  have key : ∀ (ε : ℝ), 0 < ε → ∀ u : E, ⟪a - m • d, u⟫ ≤ ε / 2 * ⟪a - m • d, d⟫ + (M - m) / (2 * ε) * ‖u‖ ^ 2 := by
    intro ε ε0 u
    let φ : ℝ → ℝ := fun t => ⟪-s (y + t • d) - (t * m) • d, u - (ε / 2) • d⟫ - t * ((M - m) / (2 * ε) * ‖u‖ ^ 2)
    have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • d) d t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y
    have ds : ∀ t : ℝ, HasDerivAt (fun t : ℝ => s (y + t • d)) (-(H (y + t • d) d)) t := fun t => by
      have := (hs (y + t • d)).comp_hasDerivAt t (dl t)
      exact this
    have dφ : ∀ t : ℝ, HasDerivAt φ (⟪H (y + t • d) d - m • d, u - (ε / 2) • d⟫ - (M - m) / (2 * ε) * ‖u‖ ^ 2) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (t * m) • d) (m • d) t := by
        simpa using ((hasDerivAt_id t).mul_const m).smul_const d
      have h2 := ((ds t).fun_neg.fun_sub h1).inner ℝ (hasDerivAt_const t (u - (ε / 2) • d))
      have h3 := h2.fun_sub ((hasDerivAt_id t).mul_const ((M - m) / (2 * ε) * ‖u‖ ^ 2))
      have e : ⟪H (y + t • d) d - m • d, u - (ε / 2) • d⟫ - (M - m) / (2 * ε) * ‖u‖ ^ 2 =
          ⟪-s (y + t • d) - (t * m) • d, 0⟫ + ⟪- -(H (y + t • d) d) - m • d, u - (ε / 2) • d⟫ -
            1 * ((M - m) / (2 * ε) * ‖u‖ ^ 2) := by rw [inner_zero_right, neg_neg, zero_add, one_mul]
      rw [e]; exact h3
    have neg : ∀ t : ℝ, ⟪H (y + t • d) d - m • d, u - (ε / 2) • d⟫ - (M - m) / (2 * ε) * ‖u‖ ^ 2 ≤ 0 := fun t => by
      have p := lo (y + t • d) (ε • d - u)
      have q := hi (y + t • d) u
      have sm := sym (y + t • d) d u
      have c1 : ⟪d, u⟫ = ⟪u, d⟫ := real_inner_comm _ _
      have c2 : ⟪d, H (y + t • d) u⟫ = ⟪H (y + t • d) u, d⟫ := real_inner_comm _ _
      rw [← real_inner_self_eq_norm_sq] at p q ⊢
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real] at p ⊢
      have : (⟪H (y + t • d) d, u⟫ - m * ⟪d, u⟫ - (ε / 2 * ⟪H (y + t • d) d, d⟫ - ε / 2 * (m * ⟪d, d⟫))
          - (M - m) / (2 * ε) * ⟪u, u⟫) * (2 * ε) ≤ 0 := by
        have : (⟪H (y + t • d) d, u⟫ - m * ⟪d, u⟫ - (ε / 2 * ⟪H (y + t • d) d, d⟫ - ε / 2 * (m * ⟪d, d⟫))
          - (M - m) / (2 * ε) * ⟪u, u⟫) * (2 * ε) = 2 * ε * (⟪H (y + t • d) d, u⟫ - m * ⟪d, u⟫)
          - ε ^ 2 * (⟪H (y + t • d) d, d⟫ - m * ⟪d, d⟫) - (M - m) * ⟪u, u⟫ := by field_simp
        rw [this]
        rw [c1, sm, c2] at *
        nlinarith
      have := nonpos_of_mul_nonpos_left this (by positivity)
      linarith
    have anti : Antitone φ := antitone_of_deriv_nonpos (fun t => (dφ t).differentiableAt)
      fun t => by rw [(dφ t).deriv]; exact neg t
    have h01 := anti (zero_le_one' ℝ)
    simp only [φ, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero] at h01
    have e1 : y + d = x := by rw [hd]; abel
    rw [e1] at h01
    have e2 : -s x - m • d = (a - m • d) - s y := by rw [ha]; abel
    rw [e2, inner_sub_left, inner_neg_left] at h01
    have e3 : ⟪a - m • d, u - (ε / 2) • d⟫ = ⟪a - m • d, u⟫ - ε / 2 * ⟪a - m • d, d⟫ := by
      rw [inner_sub_right, inner_smul_right]
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = a - m • d := ⟨_, rfl⟩
  rw [← hb] at key ⊢
  have goal : ⟪b, M • d - a⟫ = (M - m) * ⟪b, d⟫ - ‖b‖ ^ 2 := by
    have : M • d - a = (M - m) • d - b := by rw [hb]; module
    rw [this, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [goal]
  have kb : ∀ ε : ℝ, 0 < ε → ‖b‖ ^ 2 ≤ ε / 2 * ⟪b, d⟫ + (M - m) / (2 * ε) * ‖b‖ ^ 2 := fun ε ε0 => by
    have := key ε ε0 b; rwa [real_inner_self_eq_norm_sq] at this
  rcases mM.eq_or_lt with rfl | hlt
  · -- equal bounds: `b = 0`
    have : ‖b‖ ^ 2 ≤ 0 := by
      refine le_of_forall_pos_le_add fun η η0 => ?_
      have := kb (2 * (η / (1 + |⟪b, d⟫|))) (by positivity)
      have z : 2 * (η / (1 + |⟪b, d⟫|)) / 2 * ⟪b, d⟫ ≤ η := by
        have : ⟪b, d⟫ ≤ 1 + |⟪b, d⟫| := by linarith [le_abs_self ⟪b, d⟫]
        calc _ = η / (1 + |⟪b, d⟫|) * ⟪b, d⟫ := by ring
          _ ≤ η / (1 + |⟪b, d⟫|) * (1 + |⟪b, d⟫|) := by gcongr
          _ = η := by field_simp
      simp only [sub_self, zero_div, zero_mul, add_zero] at this
      linarith
    have := sq_nonneg ‖b‖
    simp only [sub_self, zero_mul]; linarith
  · have hp : 0 < M - m := sub_pos.mpr hlt
    have := kb (M - m) hp
    have e : (M - m) / (2 * (M - m)) = 1 / 2 := by field_simp
    rw [e] at this; linarith

/-- A quadratic target is an example: `s x = -(A x)` with `m ≤ A ≤ M`. -/
theorem tgt_linear {A : E →L[ℝ] E} (m0 : 0 < m) (mM : m ≤ M) (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (lo : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (hi : ∀ v, ⟪A v, v⟫ ≤ M * ‖v‖ ^ 2) : Tgt (fun x => -(A x)) m M :=
  tgt_of_hessian (H := fun _ => A) m0 mM (fun x => A.hasFDerivAt.fun_neg) (fun _ => sym) (fun _ => lo) fun _ => hi

end RTS.RateTarget
