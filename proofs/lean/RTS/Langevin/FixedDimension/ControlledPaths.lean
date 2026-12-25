import Mathlib
/-!
# Controlled paths in the coordinates `(ψ, R)` (part of `res:finiteD`(i))

The recursion `ψ' = ψ + e·n + F (h, (ψ, R), e)`, `R' = R + h H (h, (ψ, R), e)` with noise `e = ξ + (B (k+1) - B k) n`. On a time
span `N h = θ²` with `h ≤ θ⁴` the path stays near its start (`stay`), and two controls `B`, `B'` with the same `ξ` give paths
whose difference is the difference of the controls up to `O(θ²)` in the angle and `O(θ³)` in `R` (`diff`, `diffR`). No probability
is used here.
-/
open Real Finset
open scoped RealInnerProductSpace

namespace RTS.FinDPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform bounds for the two functions of the recursion on a set `Kb` of states. -/
structure Loc (Kb : Set (ℝ × ℝ)) (F H : ℝ × (ℝ × ℝ) × E → ℝ) (C δ : ℝ) : Prop where
  C1 : 1 ≤ C
  d0 : 0 < δ
  d1 : δ ≤ 1
  e1 : ∀ h, 0 ≤ h → h ≤ δ → ∀ p ∈ Kb, ∀ η : E, ‖η‖ ≤ δ → |F (h, p, η)| ≤ C * (h + ‖η‖ ^ 2)
  e2 : ∀ h, 0 ≤ h → h ≤ δ → ∀ p ∈ Kb, ∀ p' ∈ Kb, ∀ η η' : E, ‖η‖ ≤ δ → ‖η'‖ ≤ δ →
    |F (h, p, η) - F (h, p', η')| ≤ C * ((h + ‖η‖ ^ 2) * ‖p - p'‖ + (h + ‖η‖ + ‖η'‖) * ‖η - η'‖)
  e3 : ∀ h, 0 ≤ h → h ≤ δ → ∀ p₀ ∈ Kb, ∀ p ∈ Kb, ∀ p' ∈ Kb, ∀ η η' : E, ‖η‖ ≤ δ → ‖η'‖ ≤ δ →
    |H (h, p, η) - H (h, p', η') - 2 * √p₀.2 * cos p₀.1 * (p.1 - p'.1)| ≤
      C * (|p.2 - p'.2| + ‖η - η'‖ + (h + ‖η‖ + ‖η'‖ + ‖p - p₀‖ + ‖p' - p₀‖) * |p.1 - p'.1|)
  e4 : ∀ h, 0 ≤ h → h ≤ δ → ∀ p₀ ∈ Kb, ∀ p ∈ Kb, ∀ η : E, ‖η‖ ≤ δ → |H (h, p, η) - 2 * √p₀.2 * sin p₀.1| ≤
      C * (h + ‖η‖ + ‖p - p₀‖)
  e5 : ∀ h, 0 ≤ h → h ≤ δ → ∀ p ∈ Kb, ∀ η : E, ‖η‖ ≤ δ → |H (h, p, η)| ≤ C
  e6 : ∀ h, 0 ≤ h → h ≤ δ → ∀ p ∈ Kb, ∀ p' ∈ Kb, ∀ η η' : E, ‖η‖ ≤ δ → ‖η'‖ ≤ δ →
    |H (h, p, η) - H (h, p', η')| ≤ C * (‖p - p'‖ + ‖η - η'‖)
  c1 : ∀ p ∈ Kb, 1 / C ≤ 2 * √p.2 * cos p.1 ∧ 2 * √p.2 * cos p.1 ≤ C

/-- The recursion. -/
noncomputable def pt (F H : ℝ × (ℝ × ℝ) × E → ℝ) (n : E) (h : ℝ) (p₀ : ℝ × ℝ) (e : ℕ → E) : ℕ → ℝ × ℝ
  | 0 => p₀
  | k + 1 => ((pt F H n h p₀ e k).1 + ⟪e k, n⟫ + F (h, pt F H n h p₀ e k, e k),
      (pt F H n h p₀ e k).2 + h * H (h, pt F H n h p₀ e k, e k))

/-- The scales: `N h = θ²`, `h ≤ θ⁴`, and noise weights `g k ≥ h` with sum at most `S θ²`. -/
structure Sc (θ h : ℝ) (N : ℕ) (S : ℝ) (g : ℕ → ℝ) : Prop where
  θ0 : 0 < θ
  θ1 : θ ≤ 1
  h0 : 0 < h
  hN : N * h = θ ^ 2
  h4 : h ≤ θ ^ 4
  g0 : ∀ k, h ≤ g k
  gS : ∑ k ∈ range N, g k ≤ S * θ ^ 2

variable {θ h S : ℝ} {N : ℕ} {g : ℕ → ℝ}

theorem Sc.part (sc : Sc θ h N S g) {k : ℕ} (hk : k ≤ N) : 0 ≤ ∑ i ∈ range k, g i ∧ ∑ i ∈ range k, g i ≤ S * θ ^ 2 ∧
    (k : ℝ) * h ≤ θ ^ 2 := by
  have g1 : ∀ i, 0 ≤ g i := fun i => sc.h0.le.trans (sc.g0 i)
  refine ⟨sum_nonneg fun i _ => g1 i, le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ => g1 i) sc.gS, ?_⟩
  rw [← sc.hN]
  have := sc.h0.le
  gcongr

theorem Sc.h2 (sc : Sc θ h N S g) : h ≤ θ ^ 2 ∧ θ ^ 2 ≤ θ ∧ θ ^ 2 ≤ 1 := by
  have a := sc.θ0
  have b := sc.θ1
  have c : θ ^ 2 ≤ 1 := pow_le_one₀ a.le b
  refine ⟨sc.h4.trans ?_, by nlinarith, c⟩
  calc θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
    _ ≤ θ ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

theorem Sc.lin (sc : Sc θ h N S g) {a : ℝ} (a0 : 0 ≤ a) : 2 * (h * a) ≤ θ ^ 2 * (h + a ^ 2) := by
  have h1 : 0 ≤ θ ^ 2 * (θ ^ 2 * (h + a ^ 2) - 2 * (h * a)) := by
    have := mul_nonneg sc.h0.le (sub_nonneg.mpr sc.h4)
    nlinarith [sq_nonneg (θ ^ 2 * a - h)]
  have := nonneg_of_mul_nonneg_right h1 (pow_pos sc.θ0 2)
  linarith

/-- `h (h + a + a') ≤ 4 θ² g` for noises of size `a`, `a'`. -/
theorem Sc.lin2 (sc : Sc θ h N S g) {a a' : ℝ} (a0 : 0 ≤ a) (a0' : 0 ≤ a') {k : ℕ} (h1 : h + a ^ 2 ≤ 3 * g k)
    (h2 : h + a' ^ 2 ≤ 3 * g k) :
    h * (h + a + a') ≤ 4 * θ ^ 2 * g k := by
  have t := pow_pos sc.θ0 2
  have b1 := (sc.lin a0).trans (mul_le_mul_of_nonneg_left h1 t.le)
  have b2 := (sc.lin a0').trans (mul_le_mul_of_nonneg_left h2 t.le)
  have b3 : h * h ≤ θ ^ 2 * g k := mul_le_mul sc.h2.1 (sc.g0 k) sc.h0.le t.le
  linarith

variable {Kb : Set (ℝ × ℝ)} {F H : ℝ × (ℝ × ℝ) × E → ℝ} {C δ : ℝ} {n : E} {p₀ : ℝ × ℝ} {ξ : ℕ → E} {B B' : ℕ → ℝ}

/-- The noise with the control `B`. -/
noncomputable def ee (n : E) (ξ : ℕ → E) (B : ℕ → ℝ) (k : ℕ) : E := ξ k + (B (k + 1) - B k) • n

theorem inner_ee (hn : ‖n‖ = 1) (k : ℕ) : ⟪ee n ξ B k, n⟫ = ⟪ξ k, n⟫ + (B (k + 1) - B k) := by
  rw [ee, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn]; simp

theorem ee_sub (k : ℕ) : ee n ξ B k - ee n ξ B' k = (B (k + 1) - B k - (B' (k + 1) - B' k)) • n := by
  rw [ee, ee, sub_smul (B (k + 1) - B k)]; abel

theorem pnorm {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : ‖((a, b) : ℝ × ℝ)‖ ≤ M := by
  rw [Prod.norm_def]; exact max_le ha hb

/-- **The path stays near its start.** -/
theorem stay (L : Loc Kb F H C δ) (hn : ‖n‖ = 1) (sc : Sc θ h N S g) (hd : h ≤ δ) (B0 : B 0 = 0) {β c₁ μ : ℝ}
    (he : ∀ k < N, ‖ee n ξ B k‖ ≤ δ ∧ h + ‖ee n ξ B k‖ ^ 2 ≤ 3 * g k) (hB : ∀ k ≤ N, |B k| ≤ β)
    (hξ : ∀ k ≤ N, |∑ i ∈ range k, ⟪ξ i, n⟫| ≤ c₁ * θ) (hp : ∀ p, ‖p - p₀‖ ≤ μ → p ∈ Kb)
    (small : c₁ * θ + β + (3 * C * S + C) * θ ^ 2 ≤ μ) :
    ∀ k ≤ N, ‖pt F H n h p₀ (ee n ξ B) k - p₀‖ ≤ c₁ * θ + β + (3 * C * S + C) * θ ^ 2 := by
  have C0 : 0 < C := zero_lt_one.trans_le L.C1
  have b0 : 0 ≤ β := (abs_nonneg _).trans (hB 0 (by omega))
  have c0 : 0 ≤ c₁ * θ := (abs_nonneg _).trans (hξ 0 (by omega))
  have S0 : 0 ≤ S * θ ^ 2 := (sc.part (k := 0) (by omega)).1.trans (sc.part (k := 0) (by omega)).2.1
  have t0 := pow_pos sc.θ0 2
  -- the norm bound from the two components
  have nb : ∀ k ≤ N, |(pt F H n h p₀ (ee n ξ B) k).1 - p₀.1 - ∑ i ∈ range k, ⟪ξ i, n⟫ - B k| ≤ 3 * C * ∑ i ∈ range k, g i →
      |(pt F H n h p₀ (ee n ξ B) k).2 - p₀.2| ≤ C * (k * h) →
      ‖pt F H n h p₀ (ee n ξ B) k - p₀‖ ≤ c₁ * θ + β + (3 * C * S + C) * θ ^ 2 := by
    intro k hk a1 a2
    obtain ⟨s1, s2, s3⟩ := sc.part hk
    have a3 : 3 * C * ∑ i ∈ range k, g i ≤ 3 * C * (S * θ ^ 2) := by gcongr
    have a4 : C * (k * h) ≤ C * θ ^ 2 := by gcongr
    have k1 : 0 ≤ C * θ ^ 2 := by positivity
    have k2 : 0 ≤ 3 * C * (S * θ ^ 2) := by positivity
    obtain ⟨u1, u2⟩ := abs_le.mp a1
    obtain ⟨u3, u4⟩ := abs_le.mp (hB k hk)
    obtain ⟨u5, u6⟩ := abs_le.mp (hξ k hk)
    refine pnorm ?_ ?_
    · rw [abs_le]; constructor <;> linarith
    · linarith
  have key : ∀ k ≤ N, |(pt F H n h p₀ (ee n ξ B) k).1 - p₀.1 - ∑ i ∈ range k, ⟪ξ i, n⟫ - B k| ≤ 3 * C * ∑ i ∈ range k, g i ∧
      |(pt F H n h p₀ (ee n ξ B) k).2 - p₀.2| ≤ C * (k * h) := by
    intro k
    induction k with
    | zero => intro _; simp [pt, B0]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have mem := hp _ ((nb k (by omega) i1 i2).trans small)
      obtain ⟨q1, q2⟩ := he k (by omega)
      have f1 := (L.e1 h sc.h0.le hd _ mem _ q1).trans (mul_le_mul_of_nonneg_left q2 C0.le)
      have f2 := L.e5 h sc.h0.le hd _ mem _ q1
      simp only [pt, sum_range_succ]
      rw [inner_ee hn]
      constructor
      · set a := (pt F H n h p₀ (ee n ξ B) k).1
        set f := F (h, pt F H n h p₀ (ee n ξ B) k, ee n ξ B k)
        have e : a + (⟪ξ k, n⟫ + (B (k + 1) - B k)) + f - p₀.1 - (∑ i ∈ range k, ⟪ξ i, n⟫ + ⟪ξ k, n⟫) - B (k + 1) =
            (a - p₀.1 - ∑ i ∈ range k, ⟪ξ i, n⟫ - B k) + f := by ring
        rw [e]
        exact (abs_add_le _ _).trans (by linarith)
      · set a := (pt F H n h p₀ (ee n ξ B) k).2
        set f := H (h, pt F H n h p₀ (ee n ξ B) k, ee n ξ B k)
        have e : a + h * f - p₀.2 = (a - p₀.2) + h * f := by ring
        have : |h * f| ≤ h * C := by rw [abs_mul, abs_of_pos sc.h0]; have := sc.h0.le; gcongr
        rw [e]
        refine (abs_add_le _ _).trans ?_
        push_cast; linarith
  exact fun k hk => nb k hk (key k hk).1 (key k hk).2

/-- **Two controls, first estimate.** -/
theorem diff (L : Loc Kb F H C δ) (hn : ‖n‖ = 1) (sc : Sc θ h N S g) (hd : h ≤ δ) (B0 : B 0 = 0) (B0' : B' 0 = 0) {A D : ℝ}
    (A0 : 0 ≤ A)
    (D0 : 0 ≤ D) (he : ∀ k < N, ‖ee n ξ B k‖ ≤ δ ∧ h + ‖ee n ξ B k‖ ^ 2 ≤ 3 * g k)
    (he' : ∀ k < N, ‖ee n ξ B' k‖ ≤ δ ∧ h + ‖ee n ξ B' k‖ ^ 2 ≤ 3 * g k)
    (hB : ∀ k ≤ N, |B k - B' k| ≤ A * D) (hB' : ∀ k < N, θ ^ 2 * |B (k + 1) - B k - (B' (k + 1) - B' k)| ≤ A * D * h)
    (hp : ∀ k ≤ N, pt F H n h p₀ (ee n ξ B) k ∈ Kb) (hp' : ∀ k ≤ N, pt F H n h p₀ (ee n ξ B') k ∈ Kb)
    (s1 : C * (7 * A + 3) * (S * θ ^ 2) ≤ 1) (s2 : C * (2 * A + 1) * θ ^ 2 ≤ 1) :
    ∀ k ≤ N, |(pt F H n h p₀ (ee n ξ B) k).1 - (pt F H n h p₀ (ee n ξ B') k).1 - (B k - B' k)| ≤
        C * (7 * A + 3) * (∑ i ∈ range k, g i) * D ∧
      |(pt F H n h p₀ (ee n ξ B) k).2 - (pt F H n h p₀ (ee n ξ B') k).2| ≤ C * (2 * A + 1) * (k * h) * D := by
  have C0 : 0 < C := zero_lt_one.trans_le L.C1
  have t0 := pow_pos sc.θ0 2
  have h0 := sc.h0
  intro k
  induction k with
  | zero => intro _; simp [pt, B0, B0']
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨g1, g2, g3⟩ := sc.part (k := k) (by omega)
    obtain ⟨q1, q2⟩ := he k (by omega)
    obtain ⟨q1', q2'⟩ := he' k (by omega)
    have m := hp k (by omega)
    have m' := hp' k (by omega)
    have b1 := hB k (by omega)
    have b2 := hB' k (by omega)
    simp only [pt, sum_range_succ]
    rw [inner_ee hn, inner_ee hn]
    set p := pt F H n h p₀ (ee n ξ B) k
    set p' := pt F H n h p₀ (ee n ξ B') k
    set e := ee n ξ B k with hee
    set e' := ee n ξ B' k with hee'
    have ne : ‖e - e'‖ = |B (k + 1) - B k - (B' (k + 1) - B' k)| := by
      rw [hee, hee', ee_sub, norm_smul, hn, mul_one, norm_eq_abs]
    rw [← ne] at b2
    have u1 : C * (7 * A + 3) * (∑ i ∈ range k, g i) * D ≤ D := by
      calc _ ≤ C * (7 * A + 3) * (S * θ ^ 2) * D := by gcongr
        _ ≤ 1 * D := by gcongr
        _ = D := one_mul D
    have u2 : C * (2 * A + 1) * (k * h) * D ≤ D := by
      calc _ ≤ C * (2 * A + 1) * θ ^ 2 * D := by gcongr
        _ ≤ 1 * D := by gcongr
        _ = D := one_mul D
    have pp : ‖p - p'‖ ≤ (A + 1) * D := by
      refine pnorm ?_ ?_
      · obtain ⟨v1, v2⟩ := abs_le.mp (i1.trans u1)
        obtain ⟨v3, v4⟩ := abs_le.mp b1
        rw [abs_le]; constructor <;> linarith
      · have := mul_nonneg A0 D0; linarith
    have gk : 0 ≤ g k := h0.le.trans (sc.g0 k)
    have f1 : |F (h, p, e) - F (h, p', e')| ≤ C * (7 * A + 3) * g k * D := by
      refine (L.e2 h h0.le hd p m p' m' e e' q1 q1').trans ?_
      have w1 : (h + ‖e‖ ^ 2) * ‖p - p'‖ ≤ 3 * g k * ((A + 1) * D) := by gcongr
      have w2 : (h + ‖e‖ + ‖e'‖) * ‖e - e'‖ ≤ 4 * A * D * g k := by
        have l := sc.lin2 (norm_nonneg e) (norm_nonneg e') q2 q2'
        have z : 0 ≤ h + ‖e‖ + ‖e'‖ := by positivity
        have : θ ^ 2 * ((h + ‖e‖ + ‖e'‖) * ‖e - e'‖) ≤ θ ^ 2 * (4 * A * D * g k) := by
          calc _ = (h + ‖e‖ + ‖e'‖) * (θ ^ 2 * ‖e - e'‖) := by ring
            _ ≤ (h + ‖e‖ + ‖e'‖) * (A * D * h) := by gcongr
            _ = A * D * (h * (h + ‖e‖ + ‖e'‖)) := by ring
            _ ≤ A * D * (4 * θ ^ 2 * g k) := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_left this t0
      calc _ ≤ C * (3 * g k * ((A + 1) * D) + 4 * A * D * g k) := by gcongr
        _ = _ := by ring
    have f2 : |H (h, p, e) - H (h, p', e')| ≤ C * (2 * A + 1) * D := by
      refine (L.e6 h h0.le hd p m p' m' e e' q1 q1').trans ?_
      have : ‖e - e'‖ ≤ A * D := by
        have : θ ^ 2 * ‖e - e'‖ ≤ θ ^ 2 * (A * D) := by
          calc _ ≤ A * D * h := b2
            _ ≤ A * D * θ ^ 2 := by gcongr; exact sc.h2.1
            _ = _ := by ring
        exact le_of_mul_le_mul_left this t0
      calc _ ≤ C * ((A + 1) * D + A * D) := by gcongr
        _ = _ := by ring
    constructor
    · have ex : p.1 + (⟪ξ k, n⟫ + (B (k + 1) - B k)) + F (h, p, e) - (p'.1 + (⟪ξ k, n⟫ + (B' (k + 1) - B' k)) + F (h, p', e')) -
          (B (k + 1) - B' (k + 1)) = (p.1 - p'.1 - (B k - B' k)) + (F (h, p, e) - F (h, p', e')) := by ring
      rw [ex]
      refine (abs_add_le _ _).trans ((add_le_add i1 f1).trans (le_of_eq ?_))
      ring
    · have ex : p.2 + h * H (h, p, e) - (p'.2 + h * H (h, p', e')) = (p.2 - p'.2) + h * (H (h, p, e) - H (h, p', e')) := by ring
      have : |h * (H (h, p, e) - H (h, p', e'))| ≤ h * (C * (2 * A + 1) * D) := by rw [abs_mul, abs_of_pos h0]; gcongr
      rw [ex]
      refine (abs_add_le _ _).trans ((add_le_add i2 this).trans (le_of_eq ?_))
      push_cast; ring

/-- **Two controls, the difference of `R` to leading order.** -/
theorem diffR (L : Loc Kb F H C δ) (sc : Sc θ h N S g) (hd : h ≤ δ) {A D K₀ : ℝ} (A0 : 0 ≤ A) (S0 : 0 ≤ S)
    (D0 : 0 ≤ D) (he : ∀ k < N, ‖ee n ξ B k‖ ≤ δ ∧ h + ‖ee n ξ B k‖ ^ 2 ≤ 3 * g k)
    (he' : ∀ k < N, ‖ee n ξ B' k‖ ≤ δ ∧ h + ‖ee n ξ B' k‖ ^ 2 ≤ 3 * g k) (hn : ‖n‖ = 1)
    (hB : ∀ k ≤ N, |B k - B' k| ≤ A * D) (hB' : ∀ k < N, θ ^ 2 * |B (k + 1) - B k - (B' (k + 1) - B' k)| ≤ A * D * h)
    (hp : ∀ k ≤ N, pt F H n h p₀ (ee n ξ B) k ∈ Kb) (hp' : ∀ k ≤ N, pt F H n h p₀ (ee n ξ B') k ∈ Kb)
    (hq : ∀ k ≤ N, ‖pt F H n h p₀ (ee n ξ B) k - p₀‖ ≤ K₀ * θ) (hq' : ∀ k ≤ N, ‖pt F H n h p₀ (ee n ξ B') k - p₀‖ ≤ K₀ * θ)
    (s1 : C * (7 * A + 3) * (S * θ ^ 2) ≤ 1)
    (d : ∀ k ≤ N, |(pt F H n h p₀ (ee n ξ B) k).1 - (pt F H n h p₀ (ee n ξ B') k).1 - (B k - B' k)| ≤
        C * (7 * A + 3) * (∑ i ∈ range k, g i) * D ∧
      |(pt F H n h p₀ (ee n ξ B) k).2 - (pt F H n h p₀ (ee n ξ B') k).2| ≤ C * (2 * A + 1) * (k * h) * D) :
    ∀ k ≤ N, |(pt F H n h p₀ (ee n ξ B) k).2 - (pt F H n h p₀ (ee n ξ B') k).2 -
        2 * √p₀.2 * cos p₀.1 * (h * ∑ i ∈ range k, (B i - B' i))| ≤
      C * (C * (2 * A + 1) + A + (2 * K₀ + 4) * (A + 1) + C * (7 * A + 3) * S) * θ * D * (k * h + ∑ i ∈ range k, g i) := by
  have C0 : 0 < C := zero_lt_one.trans_le L.C1
  have t0 := pow_pos sc.θ0 2
  have h0 := sc.h0
  have θ0 := sc.θ0
  have K0 : 0 ≤ K₀ * θ := (norm_nonneg _).trans (hq 0 (by omega))
  have K0' : 0 ≤ K₀ := nonneg_of_mul_nonneg_left K0 θ0
  have m0 : p₀ ∈ Kb := hp 0 (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * √p₀.2 * cos p₀.1 := ⟨_, rfl⟩
  have cb := L.c1 p₀ m0
  rw [← hc] at cb
  have c0 : 0 ≤ c := (by positivity : 0 ≤ 1 / C).trans cb.1
  rw [← hc]
  intro k
  induction k with
  | zero => intro _; simp [pt]
  | succ k ih =>
    intro hk
    have i0 := ih (by omega)
    obtain ⟨i1, i2⟩ := d k (by omega)
    obtain ⟨g1, g2, g3⟩ := sc.part (k := k) (by omega)
    obtain ⟨q1, q2⟩ := he k (by omega)
    obtain ⟨q1', q2'⟩ := he' k (by omega)
    have m := hp k (by omega)
    have m' := hp' k (by omega)
    have w := hq k (by omega)
    have w' := hq' k (by omega)
    have b1 := hB k (by omega)
    have b2 := hB' k (by omega)
    simp only [pt, sum_range_succ]
    set p := pt F H n h p₀ (ee n ξ B) k
    set p' := pt F H n h p₀ (ee n ξ B') k
    set e := ee n ξ B k with hee
    set e' := ee n ξ B' k with hee'
    have ne : ‖e - e'‖ = |B (k + 1) - B k - (B' (k + 1) - B' k)| := by
      rw [hee, hee', ee_sub, norm_smul, hn, mul_one, norm_eq_abs]
    rw [← ne] at b2
    have gk : 0 ≤ g k := h0.le.trans (sc.g0 k)
    obtain ⟨t1, t2, t3⟩ := sc.h2
    have u1 : C * (7 * A + 3) * (∑ i ∈ range k, g i) * D ≤ C * (7 * A + 3) * S * θ ^ 2 * D := by
      rw [mul_assoc (C * (7 * A + 3)) S]; gcongr
    have u1' : C * (7 * A + 3) * S * θ ^ 2 * D ≤ D := by
      calc _ = C * (7 * A + 3) * (S * θ ^ 2) * D := by ring
        _ ≤ 1 * D := by gcongr
        _ = D := one_mul D
    have pp : |p.1 - p'.1| ≤ (A + 1) * D := by
      obtain ⟨v1, v2⟩ := abs_le.mp (i1.trans (u1.trans u1'))
      obtain ⟨v3, v4⟩ := abs_le.mp b1
      rw [abs_le]; constructor <;> linarith
    have r1 : |p.2 - p'.2| ≤ C * (2 * A + 1) * D * θ := by
      refine i2.trans ?_
      calc _ ≤ C * (2 * A + 1) * θ ^ 2 * D := by gcongr
        _ ≤ C * (2 * A + 1) * θ * D := by gcongr
        _ = _ := by ring
    have r2 : ‖e - e'‖ ≤ A * D * θ := by
      have : θ ^ 2 * ‖e - e'‖ ≤ θ ^ 2 * (A * D * θ) := by
        have h5 : h ≤ θ ^ 2 * θ := by
          refine sc.h4.trans ?_
          calc θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
            _ ≤ _ := by gcongr
        calc _ ≤ A * D * h := b2
          _ ≤ A * D * (θ ^ 2 * θ) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left this t0
    have r3 : h * (h + ‖e‖ + ‖e'‖) ≤ 4 * θ * g k := by
      refine (sc.lin2 (norm_nonneg e) (norm_nonneg e') q2 q2').trans ?_
      gcongr
    have f1 := L.e3 h h0.le hd p₀ m0 p m p' m' e e' q1 q1'
    rw [← hc] at f1
    have f2 : h * |H (h, p, e) - H (h, p', e') - c * (p.1 - p'.1)| ≤
        C * (C * (2 * A + 1) + A + 2 * K₀ * (A + 1)) * θ * D * h + C * (4 * (A + 1)) * θ * D * g k := by
      calc _ ≤ h * (C * (|p.2 - p'.2| + ‖e - e'‖ + (h + ‖e‖ + ‖e'‖ + ‖p - p₀‖ + ‖p' - p₀‖) * |p.1 - p'.1|)) := by gcongr
        _ = C * (h * |p.2 - p'.2| + h * ‖e - e'‖ + (h * (h + ‖e‖ + ‖e'‖)) * |p.1 - p'.1| + h * (‖p - p₀‖ + ‖p' - p₀‖) * |p.1 -
            p'.1|) := by ring
        _ ≤ C * (h * (C * (2 * A + 1) * D * θ) + h * (A * D * θ) + (4 * θ * g k) * ((A + 1) * D) +
            h * (K₀ * θ + K₀ * θ) * ((A + 1) * D)) := by gcongr
        _ = _ := by ring
    have f3 : h * |c * (p.1 - p'.1 - (B k - B' k))| ≤ C * (C * (7 * A + 3) * S) * θ * D * h := by
      rw [abs_mul, abs_of_nonneg c0]
      calc _ ≤ h * (C * (C * (7 * A + 3) * S * θ ^ 2 * D)) := by gcongr; exacts [cb.2, i1.trans u1]
        _ ≤ h * (C * (C * (7 * A + 3) * S * θ * D)) := by gcongr
        _ = _ := by ring
    have ex : p.2 + h * H (h, p, e) - (p'.2 + h * H (h, p', e')) - c * (h * (∑ i ∈ range k, (B i - B' i) + (B k - B' k))) =
        (p.2 - p'.2 - c * (h * ∑ i ∈ range k, (B i - B' i))) + h * (H (h, p, e) - H (h, p', e') - c * (p.1 - p'.1)) +
          h * (c * (p.1 - p'.1 - (B k - B' k))) := by ring
    rw [ex]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul h, abs_mul h, abs_of_pos h0]
    have k1 : 0 ≤ C * (C * (2 * A + 1) + A + 2 * K₀ * (A + 1) + C * (7 * A + 3) * S) * θ * D * g k := by positivity
    have k2 : 0 ≤ C * (4 * (A + 1)) * θ * D * h := by positivity
    refine (add_le_add (add_le_add i0 f2) f3).trans ?_
    push_cast
    linarith

/-- **The path without control, `R` to leading order.** -/
theorem base (L : Loc Kb F H C δ) (sc : Sc θ h N S g) (hd : h ≤ δ) {K₀ : ℝ} (he : ∀ k < N, ‖ee n ξ B k‖ ≤ δ ∧
    h + ‖ee n ξ B k‖ ^ 2 ≤ 3 * g k)
    (hp : ∀ k ≤ N, pt F H n h p₀ (ee n ξ B) k ∈ Kb) (hq : ∀ k ≤ N, ‖pt F H n h p₀ (ee n ξ B) k - p₀‖ ≤ K₀ * θ) :
    ∀ k ≤ N, |(pt F H n h p₀ (ee n ξ B) k).2 - p₀.2 - 2 * √p₀.2 * sin p₀.1 * (k * h)| ≤ C * (4 + K₀) * θ *
        (k * h + ∑ i ∈ range k, g i) := by
  have C0 : 0 < C := zero_lt_one.trans_le L.C1
  have t0 := pow_pos sc.θ0 2
  have h0 := sc.h0
  have θ0 := sc.θ0
  have K0 : 0 ≤ K₀ * θ := (norm_nonneg _).trans (hq 0 (by omega))
  have K0' : 0 ≤ K₀ := nonneg_of_mul_nonneg_left K0 θ0
  have m0 : p₀ ∈ Kb := hp 0 (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * √p₀.2 * sin p₀.1 := ⟨_, rfl⟩
  rw [← hc]
  intro k
  induction k with
  | zero => intro _; simp [pt]
  | succ k ih =>
    intro hk
    have i0 := ih (by omega)
    obtain ⟨q1, q2⟩ := he k (by omega)
    have m := hp k (by omega)
    have w := hq k (by omega)
    simp only [pt, sum_range_succ]
    set p := pt F H n h p₀ (ee n ξ B) k
    set e := ee n ξ B k with hee
    have gk : 0 ≤ g k := h0.le.trans (sc.g0 k)
    obtain ⟨t1, t2, t3⟩ := sc.h2
    have f1 := L.e4 h h0.le hd p₀ m0 p m e q1
    rw [← hc] at f1
    have r3 : h * (h + ‖e‖) ≤ 4 * θ * g k := by
      have := sc.lin2 (norm_nonneg e) le_rfl q2 (by nlinarith [norm_nonneg e, sq_nonneg ‖e‖])
      rw [add_zero] at this
      refine this.trans ?_
      gcongr
    have f2 : h * |H (h, p, e) - c| ≤ C * 4 * θ * g k + C * K₀ * θ * h := by
      calc _ ≤ h * (C * (h + ‖e‖ + ‖p - p₀‖)) := by gcongr
        _ = C * (h * (h + ‖e‖) + h * ‖p - p₀‖) := by ring
        _ ≤ C * (4 * θ * g k + h * (K₀ * θ)) := by gcongr
        _ = _ := by ring
    have ex : p.2 + h * H (h, p, e) - p₀.2 - c * (((k + 1 : ℕ) : ℝ) * h) = (p.2 - p₀.2 - c * (k * h)) + h *
        (H (h, p, e) - c) := by
      push_cast; ring
    rw [ex]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul h, abs_of_pos h0]
    have k1 : 0 ≤ C * K₀ * θ * g k := by positivity
    have k2 : 0 ≤ C * 4 * θ * h := by positivity
    refine (add_le_add i0 f2).trans ?_
    push_cast
    linarith

end RTS.FinDPath
