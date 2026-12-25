import RTS.Accuracy.ExplicitBias.NormalMixtureWeighted
import RTS.Accuracy.Contraction.BatchConstants

/-!
# The noise step of a batch from two halves (paper: `thm:explicit-bias`)

`Nz` collects what is used of the noise `n_b` and the damping `K_b` at a fixed position: their moments, and the mixture lemma, which says
that `K_b u + h n_b` with a random batch has the law of the normal vector `u` up to `12 h³ η³` for Lipschitz test functions. `nz_half` proves
`Nz` for two independent halves with the estimates `R a`, cut at `3/2`. The first part contains the facts on symmetric matrices.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.NearOp

open AlgoTwo CutRule CutSharp NearMix NearWgt
open RateCut (hs hs_nonneg le_hs hs_eq diag_basis)
open RateBatch (col norm_col col_add col_smul col_sum norm_col_one)

section matrices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B : E →L[ℝ] E}

/-- Cauchy–Schwarz for a nonnegative symmetric form. -/
theorem psd_cs (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) (a b : E) : ⟪A a, b⟫ ^ 2 ≤ ⟪A a, a⟫ * ⟪A b, b⟫ := by
  have h : ∀ t : ℝ, 0 ≤ ⟪A a, a⟫ * (t * t) + 2 * ⟪A a, b⟫ * t + ⟪A b, b⟫ := fun t => by
    have := A0 (t • a + b)
    have e : ⟪A b, a⟫ = ⟪A a, b⟫ := by rw [sA, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem sq_le (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) {ω : ℝ} (hω : ∀ x, ⟪A x, x⟫ ≤ ω * ‖x‖ ^ 2) (x : E) :
    ‖A x‖ ^ 2 ≤ ω * ⟪A x, x⟫ := by
  have h := psd_cs sA A0 x (A x)
  rw [real_inner_self_eq_norm_sq] at h
  have h2 := hω (A x)
  have h3 := A0 x
  by_cases c : ‖A x‖ ^ 2 = 0
  · rw [c]
    by_cases d : x = 0
    · rw [d, map_zero, inner_zero_left, mul_zero]
    · have : 0 ≤ ω := by
        have := (A0 x).trans (hω x)
        exact nonneg_of_mul_nonneg_left this (by positivity)
      positivity
  · have p : 0 < ‖A x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm c)
    refine le_of_mul_le_mul_right ?_ p
    calc ‖A x‖ ^ 2 * ‖A x‖ ^ 2 = (‖A x‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := h
      _ ≤ ⟪A x, x⟫ * (ω * ‖A x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring

variable [FiniteDimensional ℝ E]

/-- The trace. -/
noncomputable def trc (A : E →L[ℝ] E) : ℝ := ∑ i, ⟪A (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫

theorem trc_nonneg (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) : 0 ≤ trc A := sum_nonneg fun _ _ => A0 _

theorem hs_trc (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) : hs A ≤ trc A ^ 2 := by
  rw [hs, trc, sq, sum_mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (A (stdOrthonormalBasis ℝ E i))]
  refine sum_le_sum fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  exact psd_cs sA A0 _ _

theorem hs_le_trc (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) {ω : ℝ} (hω : ∀ x, ⟪A x, x⟫ ≤ ω * ‖x‖ ^ 2) : hs A ≤ ω * trc A := by
  rw [hs, trc, mul_sum]
  exact sum_le_sum fun i _ => sq_le sA A0 hω _

/-- For nonnegative matrices the squared distance is at most the sum of the squared norms. -/
theorem hs_sub (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) (B0 : ∀ x, 0 ≤ ⟪B x, x⟫) :
    hs (A - B) ≤ hs A + hs B := by
  have sAB : ∀ x y, ⟪(A - B) x, y⟫ = ⟪x, (A - B) y⟫ := fun x y => by
    simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, sA, sB]
  rw [← hs_eq sAB (eb A), ← hs_eq sA (eb A), ← hs_eq sB (eb A), ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [_root_.sub_apply, norm_sub_sq_real, eig sA, real_inner_smul_left, ← sB]
  nlinarith [mul_nonneg (ev_nonneg sA A0 i) (B0 (eb A i))]

theorem diag_comp {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) (z z' : ι → ℝ) (x : E) :
    diag u z (diag u z' x) = diag u (fun i => z i * z' i) x := by
  rw [diag_apply u z, diag_apply u fun i => z i * z' i]
  refine sum_congr rfl fun i _ => ?_
  have : ⟪u i, diag u z' x⟫ = z' i * ⟪u i, x⟫ := by rw [← diag_sym, diag_basis, real_inner_smul_left]
  rw [this]; ring_nf

/-- The root of `X - X² / 4 = 1 - (1 - X / 2)²`. -/
theorem root {X : E →L[ℝ] E} (sX : ∀ x y, ⟪X x, y⟫ = ⟪x, X y⟫) (X0 : ∀ x, 0 ≤ ⟪X x, x⟫) (X4 : ∀ x, ⟪X x, x⟫ ≤ 4 * ‖x‖ ^ 2) :
    ∃ R : E →L[ℝ] E, (∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) ∧ ∀ u, R (R u) = X u - (1 / 4 : ℝ) • X (X u) := by
  refine ⟨diag (eb X) fun i => √(ev X i - ev X i ^ 2 / 4), diag_sym _ _, fun u => ?_⟩
  have h : ∀ i, 0 ≤ ev X i - ev X i ^ 2 / 4 := fun i => by
    have h0 := ev_nonneg sX X0 i
    have h4 : ev X i ≤ 4 := by
      have := X4 (eb X i)
      rw [← ev_form sX, (eb X).norm_eq_one] at this
      linarith
    nlinarith
  rw [diag_comp]
  have e : X (X u) = diag (eb X) (fun i => ev X i * ev X i) u := by
    rw [← diag_comp, spec sX, spec sX]
  rw [e]
  rw [← spec sX u]
  rw [diag_apply, diag_apply, diag_apply, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_self_sqrt (h i), smul_smul, ← sub_smul]
  congr 1; ring

/-- What the cut removes is of second order. -/
theorem cut_rest (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) : ‖col (A - cutm (3 / 2) A)‖ ≤ hs A / 6 := by
  have sD : ∀ x y, ⟪(A - cutm (3 / 2) A) x, y⟫ = ⟪x, (A - cutm (3 / 2) A) y⟫ := fun x y => by
    simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, sA, cutm, diag_sym]
  have e : ∀ i, ‖(A - cutm (3 / 2) A) (eb A i)‖ ^ 2 = (ev A i - min (ev A i) (3 / 2)) ^ 2 := fun i => by
    rw [_root_.sub_apply, eig sA, cutm, diag_basis, ← sub_smul, norm_smul, (eb A).norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  have e2 : hs A = ∑ i, ev A i ^ 2 := by
    rw [← hs_eq sA (eb A)]
    exact sum_congr rfl fun i _ => by rw [eig sA, norm_smul, (eb A).norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  refine abs_le_of_sq_le_sq' ?_ (by have := hs_nonneg A; positivity) |>.2
  rw [norm_col, ← hs_eq sD (eb A), e2, sum_div]
  simp only [e]
  refine le_trans (sum_le_sum fun i _ => ?_) (sum_sq_le_sq_sum_of_nonneg fun i _ => (by positivity : 0 ≤ ev A i ^ 2 / 6))
  have h0 := ev_nonneg sA A0 i
  refine pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _)) ?_ 2
  rcases le_total (ev A i) (3 / 2) with c | c
  · rw [min_eq_left c]; nlinarith
  · rw [min_eq_right c]; nlinarith [sq_nonneg (ev A i - 3)]

theorem col_sq (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) : ‖col (A.comp A)‖ ≤ hs A := by
  refine abs_le_of_sq_le_sq' ?_ (hs_nonneg A) |>.2
  rw [norm_col]
  calc hs (A.comp A) ≤ ∑ i, hs A * ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2 := sum_le_sum fun i _ => le_hs sA _
    _ = hs A ^ 2 := by rw [← mul_sum, sq]; rfl

end matrices

/-- Cauchy–Schwarz for a mean. -/
theorem wcs {β : Type*} [Fintype β] {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (f g : β → ℝ) :
    (∑ b, p b * (f b * g b)) ^ 2 ≤ (∑ b, p b * f b ^ 2) * ∑ b, p b * g b ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun b => √(p b) * f b) (fun b => √(p b) * g b)
  have e1 : ∀ b, √(p b) * f b * (√(p b) * g b) = p b * (f b * g b) := fun b => by
    calc _ = √(p b) * √(p b) * (f b * g b) := by ring
      _ = _ := by rw [mul_self_sqrt (p0 b)]
  simpa only [e1, mul_pow, sq_sqrt (p0 _)] using h

theorem mean_sq {β : Type*} [Fintype β] {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (f : β → ℝ) :
    (∑ b, p b * f b) ^ 2 ≤ ∑ b, p b * f b ^ 2 := by
  have := wcs p0 f fun _ => 1
  simpa [p1] using this

/-- The third moment from the second and the fourth. -/
theorem mean_cube {β : Type*} [Fintype β] {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {f : β → ℝ} {q r : ℝ}
    (q0 : 0 ≤ q) (r0 : 0 ≤ r) (h2 : ∑ b, p b * f b ^ 2 ≤ q ^ 2) (h4 : ∑ b, p b * f b ^ 4 ≤ r ^ 2) : ∑ b, p b * f b ^ 3 ≤ q * r := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h := wcs p0 f fun b => f b ^ 2
  have e1 : ∀ b, f b * f b ^ 2 = f b ^ 3 := fun b => by ring
  have e2 : ∀ b, (f b ^ 2) ^ 2 = f b ^ 4 := fun b => by ring
  simp only [e1, e2] at h
  rw [mul_pow]
  exact h.trans (mul_le_mul h2 h4 (sum_nonneg fun b _ => mul_nonneg (p0 b) (by positivity)) (sq_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **What is used of a batch** at a fixed position: `n b` is the error of the score and `K b` the damping. `η²` measures the noise per unit
of time. The last field is the mixture lemma. -/
structure Nz {β : Type*} [Fintype β] (p : β → ℝ) (n : β → E) (K : β → E →L[ℝ] E) (h η : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  n2 : ∑ b, p b * ‖n b‖ ^ 2 ≤ η ^ 2
  n4 : ∑ b, p b * ‖n b‖ ^ 4 ≤ 3 * η ^ 4
  K1 : ∀ b u, ‖K b u‖ ≤ ‖u‖
  k : ∃ k : β → ℝ, (∀ b, 0 ≤ k b) ∧ (∀ b u, ‖u - K b u‖ ≤ k b * ‖u‖) ∧ ∑ b, p b * k b ^ 2 ≤ (3 / 5 * (h ^ 2 * η ^ 2)) ^ 2
  mix : ∀ {φ : E → ℝ} {B Λ ϑ ε : ℝ}, Continuous φ → (∀ x, |φ x| ≤ B) → 0 ≤ Λ → 0 ≤ ϑ → 32 * ϑ ≤ 1 →
    (∀ y z, |φ y - φ z| ≤ ‖y - z‖ * (Λ * exp (ϑ / 2 * ‖z‖ ^ 2))) →
    (∀ b, ϑ + (8 * ϑ * Module.finrank ℝ E + 2 * ϑ * ‖h • n b‖ ^ 2) ≤ ε) →
    |∑ b, p b * ∫ u, φ (K b u + h • n b) ∂stdGaussian E - ∫ u, φ u ∂stdGaussian E| ≤ Λ * exp ε * (12 * (h ^ 3 * η ^ 3))

section half

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {h η : ℝ}

/-- **Two independent halves.** -/
theorem nz_half (T : Half μ R v h) (h0 : 0 ≤ h) (η0 : 0 ≤ η) (n2 : ∑ b, pp μ b * ‖nv v b‖ ^ 2 ≤ η ^ 2)
    (n4 : ∑ b, pp μ b * ‖nv v b‖ ^ 4 ≤ 3 * η ^ 4) (ht : ∑ a, μ a * trc (R a) ^ 2 ≤ (h ^ 2 * η ^ 2) ^ 2) :
    Nz (pp μ) (nv v) (Ks (fun b => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2)) h η := by
  have P := T.pair (ω := 3 / 2) (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, q = h * η := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have hq2 : h ^ 2 * η ^ 2 = q ^ 2 := by rw [hq]; ring
  rw [hq2] at ht
  obtain ⟨X, hX⟩ : ∃ X : Ω × Ω → E →L[ℝ] E, X = fun b => Xm (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)) := ⟨_, rfl⟩
  have sX : ∀ b x y, ⟪X b x, y⟫ = ⟪x, X b y⟫ := fun b => by rw [hX]; exact P.sym b
  have mX := fun b e => RateCut.Xm_mem P b e
  have X0 : ∀ b x, 0 ≤ ⟪X b x, x⟫ := fun b x => by rw [hX]; exact (mX b x).1
  have X4 : ∀ b x, ⟪X b x, x⟫ ≤ 4 * ‖x‖ ^ 2 := fun b x => by
    rw [hX]; exact (mX b x).2.trans (by nlinarith [sq_nonneg ‖x‖])
  have eK : ∀ b u, Ks (fun b => cutm (3 / 2) (R b.1)) (fun b => cutm (3 / 2) (R b.2)) b u = u - (1 / 2 : ℝ) • X b u := fun b u => by
    rw [hX, Ks]; simp
  -- the traces
  have t0 : ∀ a, 0 ≤ trc (R a) := fun a => trc_nonneg (T.nn a)
  have tc : ∀ a, trc (cutm (3 / 2) (R a)) ≤ trc (R a) := fun a => sum_le_sum fun i _ => cutm_le_self (T.sym a) _
  have hc : ∀ a, (∀ x y, ⟪cutm (3 / 2) (R a) x, y⟫ = ⟪x, cutm (3 / 2) (R a) y⟫) ∧ (∀ x, 0 ≤ ⟪cutm (3 / 2) (R a) x, x⟫) := fun a =>
    ⟨P.s1 (a, a), P.n1 (a, a)⟩
  have hc1 : ∀ a, hs (cutm (3 / 2) (R a)) ≤ 3 / 2 * trc (R a) := fun a =>
    (hs_le_trc (hc a).1 (hc a).2 (P.l1 (a, a))).trans (by linarith [tc a])
  have hc2 : ∀ a, hs (cutm (3 / 2) (R a)) ≤ trc (R a) ^ 2 := fun a =>
    (hs_trc (hc a).1 (hc a).2).trans (pow_le_pow_left₀ (trc_nonneg (hc a).2) (tc a) 2)
  have hD : ∀ b : Ω × Ω, hs (cutm (3 / 2) (R b.1) - cutm (3 / 2) (R b.2)) ≤ hs (cutm (3 / 2) (R b.1)) + hs (cutm (3 / 2) (R b.2)) := fun b =>
    hs_sub (hc b.1).1 (hc b.1).2 (hc b.2).1 (hc b.2).2
  have trX : ∀ b, trc (X b) ≤ 19 / 32 * (trc (R b.1) + trc (R b.2)) := fun b => by
    have e : trc (X b) = 1 / 2 * (trc (cutm (3 / 2) (R b.1)) + trc (cutm (3 / 2) (R b.2))) +
        1 / 16 * hs (cutm (3 / 2) (R b.1) - cutm (3 / 2) (R b.2)) := by
      rw [trc, trc, trc, hs, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hX, RateCut.Xm_form P b]; rfl
    rw [e]
    have := hD b
    linarith [hc1 b.1, hc1 b.2, tc b.1, tc b.2]
  have trX0 : ∀ b, 0 ≤ trc (X b) := fun b => trc_nonneg (X0 b)
  have hT2 : ∑ b, pp μ b * (trc (R b.1) + trc (R b.2)) ^ 2 ≤ 4 * (q ^ 2) ^ 2 := by
    calc _ ≤ ∑ b, (2 * (pp μ b * trc (R b.1) ^ 2) + 2 * (pp μ b * trc (R b.2) ^ 2)) := sum_le_sum fun b _ => by
          have := mul_le_mul_of_nonneg_left (add_sq_le (a := trc (R b.1)) (b := trc (R b.2))) (P.p0 b)
          linarith
      _ = 2 * ∑ a, μ a * trc (R a) ^ 2 + 2 * ∑ a, μ a * trc (R a) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, RateCut.sum_pp_fst T fun a => trc (R a) ^ 2, RateCut.sum_pp_snd T fun a => trc (R a) ^ 2]
      _ ≤ _ := by linarith
  have hX2 : ∑ b, pp μ b * trc (X b) ^ 2 ≤ (19 / 16 * q ^ 2) ^ 2 := by
    calc _ ≤ ∑ b, (19 / 32) ^ 2 * (pp μ b * (trc (R b.1) + trc (R b.2)) ^ 2) := sum_le_sum fun b _ => by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (trX0 b) (trX b) 2) (P.p0 b)
          rw [mul_pow] at this
          linarith
      _ ≤ _ := by rw [← mul_sum]; nlinarith
  -- the roots
  choose Rb sR hR using fun b => root (sX b) (X0 b) (X4 b)
  have hRt : ∀ b, Rt (Ks (fun b => cutm (3 / 2) (R b.1)) (fun b => cutm (3 / 2) (R b.2)) b) (Rb b) := fun b =>
    { sK := fun x y => by rw [eK, eK, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sX]
      sR := sR b
      KR := fun x => by
        have e : ‖Rb b x‖ ^ 2 = ⟪X b x, x⟫ - 1 / 4 * ‖X b x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sR, hR, inner_sub_right, real_inner_smul_right, ← sX, ← sX, real_inner_self_eq_norm_sq]
        rw [e, eK, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring }
  have y0 : ∀ b, 0 ≤ √(hs (Rb b)) := fun b => sqrt_nonneg _
  have y2 : ∀ b, √(hs (Rb b)) ^ 2 ≤ trc (X b) := fun b => by
    rw [sq_sqrt (hs_nonneg _), hs, trc]
    refine sum_le_sum fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, sR, hR, inner_sub_right, real_inner_smul_right, ← sX, ← sX, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖X b (stdOrthonormalBasis ℝ E i)‖]
  have Y4 : ∑ b, pp μ b * √(hs (Rb b)) ^ 4 ≤ (19 / 16 * q ^ 2) ^ 2 := le_trans (sum_le_sum fun b _ => by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (y2 b) 2) (P.p0 b)
    rw [← pow_mul] at this; exact this) hX2
  have Y2 : ∑ b, pp μ b * √(hs (Rb b)) ^ 2 ≤ 19 / 16 * q ^ 2 := by
    refine abs_le_of_sq_le_sq' ((mean_sq P.p0 P.p1 _).trans ?_) (by positivity) |>.2
    simpa only [← pow_mul] using Y4
  have Y3 : ∑ b, pp μ b * √(hs (Rb b)) ^ 3 ≤ 1.295 * q ^ 3 := by
    refine (mean_cube P.p0 P.p1 (q := 1.09 * q) (r := 19 / 16 * q ^ 2) (by positivity) (by positivity) (Y2.trans ?_) Y4).trans ?_
    · nlinarith [sq_nonneg q]
    · nlinarith [pow_nonneg q0 3]
  have N3 : ∑ b, pp μ b * ‖h • nv v b‖ ^ 3 ≤ 1.733 * q ^ 3 := by
    have e : ∀ (j : ℕ) b, ‖h • nv v b‖ ^ j = h ^ j * ‖nv v b‖ ^ j := fun j b => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg h0]
    refine mean_cube P.p0 P.p1 (q := q) (r := 1.733 * q ^ 2) q0 (by positivity) ?_ ?_ |>.trans (le_of_eq (by ring))
    · simp only [e, mul_left_comm (pp μ _)]
      rw [← mul_sum, hq, mul_pow]; gcongr
    · simp only [e, mul_left_comm (pp μ _)]
      rw [← mul_sum]
      calc _ ≤ h ^ 4 * (3 * η ^ 4) := by gcongr
        _ = 3 * q ^ 4 := by rw [hq]; ring
        _ ≤ _ := by nlinarith [pow_nonneg q0 4]
  have N2 : ∑ b, pp μ b * ‖h • nv v b‖ ^ 2 ≤ q ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm (pp μ _)]
    rw [← mul_sum, hq, mul_pow]; gcongr
  -- the mean defect of the second moments
  obtain ⟨D, hDd⟩ : ∃ D : Ω × Ω → E →L[ℝ] E, D = fun b => cutm (3 / 2) (R b.1) - cutm (3 / 2) (R b.2) := ⟨_, rfl⟩
  have sD : ∀ b x y, ⟪D b x, y⟫ = ⟪x, D b y⟫ := fun b x y => by
    rw [hDd]; simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, (hc b.1).1, (hc b.2).1]
  obtain ⟨N, hNd⟩ : ∃ N : E →L[ℝ] E, N = ∑ a, μ a • (R a - cutm (3 / 2) (R a)) + ((-(1 / 16) : ℝ) • ∑ b, pp μ b • (D b).comp (D b) +
      (1 / 4 : ℝ) • ∑ b, pp μ b • (X b).comp (X b)) := ⟨_, rfl⟩
  obtain ⟨N', hNd'⟩ : ∃ N' : E →L[ℝ] E, N' = ∑ b, pp μ b • ((innerSL ℝ (h • nv v b)).smulRight (h • nv v b)) +
      (-1 : ℝ) • ∑ b, pp μ b • (Rb b).comp (Rb b) := ⟨_, rfl⟩
  have hN' : ∀ u, N' u = ∑ b, pp μ b • (⟪h • nv v b, u⟫ • (h • nv v b) - Rb b (Rb b u)) := fun u => by
    rw [hNd']
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, neg_smul, one_smul, smul_sub, sum_sub_distrib, _root_.neg_apply]
    rw [sub_eq_add_neg]
  have eN : N = N' := by
    have s1 : ∀ x y, ⟪N x, y⟫ = ⟪x, N y⟫ := fun x y => by
      rw [hNd]
      simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, sD, sX, _root_.sub_apply, inner_sub_left, inner_sub_right,
        T.sym, (hc _).1]
    have s2 : ∀ x y, ⟪N' x, y⟫ = ⟪x, N' y⟫ := fun x y => by
      rw [hN', hN', sum_inner, inner_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        sR, sR, real_inner_comm x (h • nv v b)]; ring
    have f : ∀ x, ⟪N x, x⟫ = ⟪N' x, x⟫ := fun x => by
      have c1 := T.noise_cov x
      have c2 : ∑ b, pp μ b * ⟪X b x, x⟫ = ∑ a, μ a * ⟪cutm (3 / 2) (R a) x, x⟫ + 1 / 16 * ∑ b, pp μ b * ‖D b x‖ ^ 2 := by
        have e : ∀ b, pp μ b * ⟪X b x, x⟫ = 1 / 2 * (pp μ b * ⟪cutm (3 / 2) (R b.1) x, x⟫) + 1 / 2 * (pp μ b * ⟪cutm (3 / 2) (R b.2) x, x⟫) +
            1 / 16 * (pp μ b * ‖D b x‖ ^ 2) := fun b => by
          rw [hX, RateCut.Xm_form P b, hDd, _root_.sub_apply]; ring
        simp only [e]
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, RateCut.sum_pp_fst T fun a => ⟪cutm (3 / 2) (R a) x, x⟫,
          RateCut.sum_pp_snd T fun a => ⟪cutm (3 / 2) (R a) x, x⟫]; ring
      have dd : ∀ b, ⟪D b (D b x), x⟫ = ‖D b x‖ ^ 2 := fun b => by rw [sD, real_inner_self_eq_norm_sq]
      have xx : ∀ b, ⟪X b (X b x), x⟫ = ‖X b x‖ ^ 2 := fun b => by rw [sX, real_inner_self_eq_norm_sq]
      have l : ⟪N x, x⟫ = ∑ a, μ a * ⟪R a x, x⟫ - ∑ a, μ a * ⟪cutm (3 / 2) (R a) x, x⟫ - 1 / 16 * ∑ b, pp μ b * ‖D b x‖ ^ 2 +
          1 / 4 * ∑ b, pp μ b * ‖X b x‖ ^ 2 := by
        rw [hNd]
        simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, inner_add_left,
          real_inner_smul_left, sum_inner, dd, xx, _root_.sub_apply, inner_sub_left, mul_sub, sum_sub_distrib]
        ring
      have r : ⟪N' x, x⟫ = ∑ b, pp μ b * (h * ⟪x, nv v b⟫) ^ 2 - ∑ b, pp μ b * ⟪X b x, x⟫ + 1 / 4 * ∑ b, pp μ b * ‖X b x‖ ^ 2 := by
        rw [hN', sum_inner, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun b _ => ?_
        simp only [real_inner_smul_left, inner_sub_left, hR, xx, real_inner_comm x (nv v b)]
        ring
      rw [l, r, c1, c2]; ring
    refine ContinuousLinearMap.ext fun x => ?_
    have s : ((N - N' : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun x y => by
      simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, inner_sub_left, inner_sub_right, s1, s2]
    have z := s.inner_map_self_eq_zero.mp fun x => by
      simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, inner_sub_left, f, sub_self]
    have := LinearMap.congr_fun z x
    simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, LinearMap.zero_apply] at this
    exact sub_eq_zero.mp this
  have nsum : ∀ {α : Type _} [Fintype α] {g : α → ℝ} (_ : ∀ a, 0 ≤ g a) (F : α → E →L[ℝ] E), ‖col (∑ a, g a • F a)‖ ≤ ∑ a, g a * ‖col (F a)‖ :=
    fun π0 F => by
      rw [col_sum]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
      rw [col_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (π0 a)]
  have B1 : √(hs N) ≤ 0.645 * q ^ 4 := by
    rw [← norm_col, sqrt_sq (norm_nonneg _), hNd, col_add, col_add, col_smul, col_smul]
    have b1 : ‖col (∑ a, μ a • (R a - cutm (3 / 2) (R a)))‖ ≤ 1 / 6 * q ^ 4 := by
      refine (nsum T.p0 _).trans ?_
      calc _ ≤ ∑ a, 1 / 6 * (μ a * trc (R a) ^ 2) := sum_le_sum fun a _ => by
            have := mul_le_mul_of_nonneg_left ((cut_rest (T.sym a) (T.nn a)).trans (div_le_div_of_nonneg_right (hs_trc (T.sym a) (T.nn a))
              (by norm_num : (0 : ℝ) ≤ 6))) (T.p0 a)
            linarith
        _ ≤ _ := by rw [← mul_sum]; nlinarith
    have b2 : ‖col (∑ b, pp μ b • (D b).comp (D b))‖ ≤ 2 * q ^ 4 := by
      refine (nsum P.p0 _).trans ?_
      calc _ ≤ ∑ b, (pp μ b * trc (R b.1) ^ 2 + pp μ b * trc (R b.2) ^ 2) := sum_le_sum fun b _ => by
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ((col_sq (sD b)).trans ?_) (P.p0 b)
            rw [hDd]; exact (hD b).trans (add_le_add (hc2 _) (hc2 _))
        _ ≤ _ := by
            rw [sum_add_distrib, RateCut.sum_pp_fst T fun a => trc (R a) ^ 2, RateCut.sum_pp_snd T fun a => trc (R a) ^ 2]; nlinarith
    have b3 : ‖col (∑ b, pp μ b • (X b).comp (X b))‖ ≤ (19 / 16) ^ 2 * q ^ 4 := by
      refine (nsum P.p0 _).trans ((sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ((col_sq (sX b)).trans (hs_trc (sX b) (X0 b))) (P.p0 b)).trans
        (hX2.trans (le_of_eq (by ring))))
    have c2 : ‖(-(1 / 16) : ℝ) • col (∑ b, pp μ b • (D b).comp (D b))‖ ≤ 1 / 16 * (2 * q ^ 4) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      exact mul_le_mul_of_nonneg_left b2 (by norm_num)
    have c3 : ‖(1 / 4 : ℝ) • col (∑ b, pp μ b • (X b).comp (X b))‖ ≤ 1 / 4 * ((19 / 16) ^ 2 * q ^ 4) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact mul_le_mul_of_nonneg_left b3 (by norm_num)
    refine (norm_add_le _ _).trans ((add_le_add b1 ((norm_add_le _ _).trans (add_le_add c2 c3))).trans ?_)
    nlinarith [pow_nonneg q0 4]
  have B2 : √(hs N) ≤ 35 / 16 * q ^ 2 := by
    rw [← norm_col, sqrt_sq (norm_nonneg _), eN, hNd', col_add, col_smul]
    have b1 : ‖col (∑ b, pp μ b • ((innerSL ℝ (h • nv v b)).smulRight (h • nv v b)))‖ ≤ q ^ 2 := by
      refine (nsum P.p0 _).trans (le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) N2)
      rw [norm_col_one, sq]
    have b2 : ‖col (∑ b, pp μ b • (Rb b).comp (Rb b))‖ ≤ 19 / 16 * q ^ 2 := by
      refine (nsum P.p0 _).trans ((sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (col_sq (sR b)) (P.p0 b)).trans (le_trans (le_of_eq
        (sum_congr rfl fun b _ => ?_)) Y2))
      rw [sq_sqrt (hs_nonneg _)]
    have c2 : ‖(-1 : ℝ) • col (∑ b, pp μ b • (Rb b).comp (Rb b))‖ ≤ 19 / 16 * q ^ 2 := by
      rw [norm_smul, norm_neg, norm_one, one_mul]; exact b2
    exact (norm_add_le _ _).trans ((add_le_add b1 c2).trans (le_of_eq (by ring)))
  have B3 : √(hs N) ≤ 1.19 * q ^ 3 := by
    have s0 := sqrt_nonneg (hs N)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc √(hs N) ^ 2 = √(hs N) * √(hs N) := sq _
      _ ≤ (0.645 * q ^ 4) * (35 / 16 * q ^ 2) := mul_le_mul B1 B2 s0 (by positivity)
      _ ≤ _ := by nlinarith [pow_nonneg q0 6]
  refine ⟨P.p0, P.p1, n2, n4, fun b u => RateCut.norm_Ks_le P (by norm_num) b u, ⟨fun b => 1 / 2 * trc (X b), fun b => by have := trX0 b; positivity,
    fun b u => ?_, ?_⟩, fun {φ B Λ ϑ ε} cφ hB Λ0 θ0 θ1 hW hε => ?_⟩
  · rw [eK, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (mul_nonneg (trX0 b) (norm_nonneg _)) |>.2) (by norm_num)
    rw [mul_pow]
    exact (le_hs (sX b) u).trans (mul_le_mul_of_nonneg_right (hs_trc (sX b) (X0 b)) (sq_nonneg _))
  · have e : ∀ b, pp μ b * (1 / 2 * trc (X b)) ^ 2 = 1 / 4 * (pp μ b * trc (X b) ^ 2) := fun b => by ring
    simp only [e]
    rw [← mul_sum, hq2]
    nlinarith [sq_nonneg (q ^ 2)]
  · have M0 : ∑ b, pp μ b • h • nv v b = 0 := by
      simp only [smul_comm (pp μ _) h]
      rw [← smul_sum, T.noise_mean, smul_zero]
    have m := mix_w P.p0 P.p1 hRt M0 (N := N) (fun u => by rw [eN]; exact hN' u) cφ hB Λ0 θ0 θ1 hW hε
    refine m.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e : ∀ b, pp μ b * (9 / 4 * ‖h • nv v b‖ ^ 3 + 45 / 8 * √(hs (Rb b)) ^ 3) =
        9 / 4 * (pp μ b * ‖h • nv v b‖ ^ 3) + 45 / 8 * (pp μ b * √(hs (Rb b)) ^ 3) := fun b => by ring
    simp only [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have : h ^ 3 * η ^ 3 = q ^ 3 := by rw [hq]; ring
    rw [this]
    nlinarith [pow_nonneg q0 3]

end half

end RTS.NearOp
