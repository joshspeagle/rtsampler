import RTS.Directional.StepRule.TwoHalvesDamping
import RTS.Directional.StepRule.FourthMomentConstant

/-!
# Scores with heavy tails (paper: `prop:heavy-tails`, `prop:no-rule`, `alg:directional`)

`tail` bounds what a cut removes by a moment of order `1 + δ`. With finite moments of order `2 + 2 δ` of the scores, `heavy_limit`
gives a lower and an upper bound for every stationary variance of the algorithm. `variance` is the exact stationary variance in
one dimension for a random factor, and `no_rule` shows that every factor that is computed from the batch alone has the wrong
variance for some scores with the same covariance.
-/

open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.HeavyTail

/-! ### The tail of the estimate -/

/-- The constant `δ^δ / (1 + δ)^(1 + δ)`. It is `1` at `δ = 0` and `1/4` at `δ = 1`. -/
noncomputable def cd (δ : ℝ) : ℝ := δ ^ δ / (1 + δ) ^ (1 + δ)

theorem cd_nonneg {δ : ℝ} (δ0 : 0 ≤ δ) : 0 ≤ cd δ := by unfold cd; positivity

theorem cd_zero : cd 0 = 1 := by simp [cd]

theorem cd_one : cd 1 = 1 / 4 := by unfold cd; norm_num

/-- **What a cut removes**, from a moment of order `1 + δ`. -/
theorem tail {δ ω z : ℝ} (δ0 : 0 ≤ δ) (ω0 : 0 < ω) (z0 : 0 ≤ z) : z - min z ω ≤ cd δ * z ^ (1 + δ) / ω ^ δ := by
  rcases le_total z ω with k | k
  · rw [min_eq_left k, sub_self]
    have := cd_nonneg δ0
    positivity
  have p : 0 < ω ^ δ := rpow_pos_of_pos ω0 δ
  rw [min_eq_right k, le_div_iff₀ p]
  rcases δ0.eq_or_lt with d | d
  · subst d; rw [cd_zero, rpow_zero, add_zero, rpow_one]; linarith
  have d1 : 0 < 1 + δ := by linarith
  have a0 : 0 ≤ z - ω := by linarith
  have b0 : 0 ≤ ω / δ := by positivity
  have g := geom_mean_le_arith_mean2_weighted (w₁ := 1 / (1 + δ)) (w₂ := δ / (1 + δ)) (by positivity) (by positivity) a0 b0
      (by field_simp)
  have e : 1 / (1 + δ) * (z - ω) + δ / (1 + δ) * (ω / δ) = z / (1 + δ) := by field_simp; ring
  rw [e] at g
  have r := rpow_le_rpow (by positivity) g d1.le
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul a0, ← rpow_mul b0, div_mul_cancel₀ _ d1.ne', div_mul_cancel₀ _
      d1.ne', rpow_one,
    div_rpow ω0.le d.le, div_rpow z0 d1.le] at r
  have q : 0 < δ ^ δ := rpow_pos_of_pos d δ
  calc (z - ω) * ω ^ δ = δ ^ δ * ((z - ω) * (ω ^ δ / δ ^ δ)) := by field_simp
    _ ≤ δ ^ δ * (z ^ (1 + δ) / (1 + δ) ^ (1 + δ)) := mul_le_mul_of_nonneg_left r q.le
    _ = _ := by unfold cd; ring

/-- The factor of the refresh is at most `1 + 2 / (γ h)`. -/
theorem coth_le {x : ℝ} (x0 : 0 < x) : (1 + exp (-x)) / (1 - exp (-x)) ≤ 1 + 2 / x := by
  have e1 : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have e2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have e3 := add_one_le_exp x
  have e4 := exp_pos (-x)
  rw [div_le_iff₀ (by linarith)]
  have k : exp (-x) * (x + 1) ≤ 1 := (mul_le_mul_of_nonneg_left e3 e4.le).trans e2.le
  have k2 : (1 + 2 / x) * (1 - exp (-x)) = 1 + exp (-x) + 2 * (1 - exp (-x) * (x + 1)) / x := by field_simp; ring
  rw [k2]
  have : 0 ≤ 2 * (1 - exp (-x) * (x + 1)) / x := div_nonneg (by linarith) x0.le
  linarith

/-- The factor of the refresh is at least `2 / (γ h)`. -/
theorem le_coth {x : ℝ} (x0 : 0 < x) : 2 / x ≤ (1 + exp (-x)) / (1 - exp (-x)) := by
  let f : ℝ → ℝ := fun y => y * (1 + exp (-y)) - 2 * (1 - exp (-y))
  have d : ∀ y, HasDerivAt f (1 - exp (-y) * (y + 1)) y := fun y => by
    have e : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-y) * -1) y := (hasDerivAt_neg y).exp
    have := ((hasDerivAt_id y).mul (e.const_add 1)).sub ((e.const_sub 1).const_mul 2)
    refine this.congr_deriv ?_
    simp only [id]; ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(d y).deriv]
    have : exp (-y) * (y + 1) ≤ exp (-y) * exp y := mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos _).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith
  have k := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr x0.le) x0.le
  have f0 : f 0 = 0 := by simp [f]
  rw [f0] at k
  have e1 : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [div_le_div_iff₀ x0 (by linarith)]
  have : f x = x * (1 + exp (-x)) - 2 * (1 - exp (-x)) := rfl
  linarith

section moments

open AlgoTwo CutSharp BatchVar CutRule NoiseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {ω h δ : ℝ}

/-- **The share of the noise that the cut removes**, from moments of order `1 + δ` of the estimate. For `δ = 1` this is
`Half.share`. -/
theorem share_tail (T : Half μ R v h) (ω0 : 0 < ω) (δ0 : 0 ≤ δ) {σ : ℝ}
    (mom : ∀ e, ∑ a, μ a * ⟪diag (eb (R a)) (fun i => ev (R a) i ^ (1 + δ)) e, e⟫ ≤ σ * ∑ a, μ a * ⟪R a e, e⟫)
        (hs : cd δ * σ < ω ^ δ) (e : E) :
    ∑ a, μ a * ⟪R a e, e⟫ ≤ (1 - cd δ * σ / ω ^ δ)⁻¹ * ⟪Cm μ R ω e, e⟫ + 0 * ‖e‖ ^ 2 := by
  have p : 0 < ω ^ δ := rpow_pos_of_pos ω0 δ
  have r : 0 < 1 - cd δ * σ / ω ^ δ := by rw [sub_pos, div_lt_one p]; exact hs
  have k : ∀ a, μ a * ⟪R a e, e⟫ ≤ μ a * ⟪cutm ω (R a) e, e⟫ +
      cd δ / ω ^ δ * (μ a * ⟪diag (eb (R a)) (fun i => ev (R a) i ^ (1 + δ)) e, e⟫) := fun a => by
    have : ⟪R a e, e⟫ ≤ ⟪cutm ω (R a) e, e⟫ + cd δ / ω ^ δ * ⟪diag (eb (R a)) (fun i => ev (R a) i ^ (1 + δ)) e, e⟫ := by
      rw [← spec (T.sym a) e, cutm, diag_form, diag_form, diag_form, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (tail δ0 ω0 (ev_nonneg (T.sym a) (T.nn a) i)) (sq_nonneg ⟪eb (R a) i, e⟫)
      calc _ = (ev (R a) i - min (ev (R a) i) ω) * ⟪eb (R a) i, e⟫ ^ 2 + min (ev (R a) i) ω * ⟪eb (R a) i, e⟫ ^ 2 := by ring
        _ ≤ cd δ * ev (R a) i ^ (1 + δ) / ω ^ δ * ⟪eb (R a) i, e⟫ ^ 2 + min (ev (R a) i) ω * ⟪eb (R a) i, e⟫ ^ 2 := by linarith
        _ = _ := by ring
    calc _ ≤ μ a * (⟪cutm ω (R a) e, e⟫ + cd δ / ω ^ δ * ⟪diag (eb (R a)) (fun i => ev (R a) i ^ (1 + δ)) e, e⟫) :=
          mul_le_mul_of_nonneg_left this (T.p0 a)
      _ = _ := by ring
  have s := sum_le_sum fun a (_ : a ∈ univ) => k a
  rw [sum_add_distrib, ← mul_sum] at s
  have k2 := mul_le_mul_of_nonneg_left (mom e) (div_nonneg (cd_nonneg δ0) p.le)
  have k3 : ⟪Cm μ R ω e, e⟫ = ∑ a, μ a * ⟪cutm ω (R a) e, e⟫ := by
    rw [Cm_apply, sum_inner]; exact sum_congr rfl fun a _ => by rw [real_inner_smul_left]
  rw [zero_mul, add_zero, ← div_eq_inv_mul, le_div_iff₀ r, k3]
  have k4 : (∑ a, μ a * ⟪R a e, e⟫) * (1 - cd δ * σ / ω ^ δ) = ∑ a, μ a * ⟪R a e, e⟫ - cd δ / ω ^ δ *
      (σ * ∑ a, μ a * ⟪R a e, e⟫) := by ring
  rw [k4]; linarith

omit [FiniteDimensional ℝ E] in
/-- The mean excess over the cut, from a moment of order `1 + δ` of a bound `Λ` for the largest eigenvalue. -/
theorem excess_tail (p0 : ∀ a, 0 ≤ μ a) (ω0 : 0 < ω) (δ0 : 0 ≤ δ) {Λ : Ω → ℝ} (Λ0 : ∀ a, 0 ≤ Λ a) :
    ∑ a, μ a * (Λ a - min (Λ a) ω) ≤ cd δ * (∑ a, μ a * Λ a ^ (1 + δ)) / ω ^ δ := by
  rw [mul_sum, sum_div]
  refine sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (tail δ0 ω0 (Λ0 a)) (p0 a)).trans (le_of_eq ?_)
  ring

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E}

/-- A bound for the largest eigenvalue of a half estimate. -/
noncomputable def La (ξ : ι → E) (h : ℝ) (β : J → ι) : ℝ :=
  h ^ 2 / (2 * (Fintype.card J - 1)) * ∑ j, (Fintype.card J : ℝ)⁻¹ * ‖ξ (β j)‖ ^ 2

omit [FiniteDimensional ℝ E] [DecidableEq J] [Fintype ι] in
theorem La_nonneg (hN : 2 ≤ Fintype.card J) (β : J → ι) : 0 ≤ La ξ h β := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  unfold La; positivity

omit [FiniteDimensional ℝ E] in
theorem top_le (hN : 2 ≤ Fintype.card J) (β : J → ι) (x : E) : ⟪Rb ξ h β x, x⟫ ≤ La ξ h β * ‖x‖ ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : 0 < (Fintype.card J : ℝ) := by linarith
  have n1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  change ⟪(1 / 2 : ℝ) • Zh ξ h β x, x⟫ ≤ _
  rw [real_inner_smul_left, Zh_form]
  have s : ∑ j, ⟪ξ (β j), x⟫ = Fintype.card J * ⟪av ξ β, x⟫ := by
    rw [av, real_inner_smul_left, sum_inner, ← mul_assoc, mul_inv_cancel₀ n0.ne', one_mul]
  have t : ∑ j, ⟪ξ (β j) - av ξ β, x⟫ ^ 2 = ∑ j, ⟪ξ (β j), x⟫ ^ 2 - Fintype.card J * ⟪av ξ β, x⟫ ^ 2 := by
    have : ∀ j, ⟪ξ (β j) - av ξ β, x⟫ ^ 2 = ⟪ξ (β j), x⟫ ^ 2 - 2 * ⟪av ξ β, x⟫ * ⟪ξ (β j), x⟫ + ⟪av ξ β, x⟫ ^ 2 := fun j => by
      rw [inner_sub_left]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [s]; ring
  have u : ∑ j, ⟪ξ (β j) - av ξ β, x⟫ ^ 2 ≤ (∑ j, ‖ξ (β j)‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [t, sum_mul]
    have a : ∑ j, ⟪ξ (β j), x⟫ ^ 2 ≤ ∑ j, ‖ξ (β j)‖ ^ 2 * ‖x‖ ^ 2 := sum_le_sum fun j _ => by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have b : 0 ≤ Fintype.card J * ⟪av ξ β, x⟫ ^ 2 := by positivity
    linarith
  have m := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1 / 2 * (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))))
  refine le_trans (le_of_eq (by ring)) (m.trans (le_of_eq ?_))
  unfold La; rw [← mul_sum]; field_simp

/-- **The moment of order `1 + δ` of the bound**, from the moments of order `2 + 2 δ` of the scores. -/
theorem La_moment (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (δ0 : 0 ≤ δ) :
    ∑ β : J → ι, pr w β * La ξ h β ^ (1 + δ) ≤ (h ^ 2 / (2 * (Fintype.card J - 1))) ^ (1 + δ) * ∑ x,
        w x * (‖ξ x‖ ^ 2) ^ (1 + δ) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  have k : ∀ β : J → ι, La ξ h β ^ (1 + δ) ≤ (h ^ 2 / (2 * (Fintype.card J - 1))) ^ (1 + δ) *
      ∑ j, (Fintype.card J : ℝ)⁻¹ * (‖ξ (β j)‖ ^ 2) ^ (1 + δ) := fun β => by
    unfold La
    rw [mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine rpow_arith_mean_le_arith_mean_rpow univ (fun _ => (Fintype.card J : ℝ)⁻¹) (fun j => ‖ξ (β j)‖ ^ 2)
        (fun j _ => by positivity) ?_
      (fun j _ => by positivity) (by linarith)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ n0]
  have a := Ex_mono (w := w) w0 k
  rw [Ex_mul, Ex_sum] at a
  simp only [Ex_mul, fun j : J => Ex_single w1 j fun x => (‖ξ x‖ ^ 2) ^ (1 + δ), sum_const, card_univ, nsmul_eq_mul] at a
  rw [← mul_assoc (Fintype.card J : ℝ), mul_inv_cancel₀ n0, one_mul] at a
  exact a

variable [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E} {m : E}

/-- **Bounds with moments of order `2 + 2 δ` of the scores.** The kick noise has eigenvalues at most `0.4` and `h² H` at most
`0.16`. Every stationary variance of the algorithm is at least `0.841` times its value under the target, and the noise that the
cut misses adds at most a term of order `h^(1 + 2 δ)`. For `δ = 0` only the variance of the scores enters. -/
theorem heavy_limit (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (δ0 : 0 ≤ δ) {γ : ℝ}
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.146 (1 + 0.354 * (cd δ / (3 / 2) ^ δ * (h ^ 2 / (2 * (Fintype.card J - 1))) ^ (1 + δ) * ∑ x,
            w x * (‖ξ x‖ ^ 2) ^ (1 + δ)) *
          (1 + 2 / (γ * h))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have L0 := fun β : J → ι => La_nonneg (ξ := ξ) (h := h) hN β
  obtain ⟨I, h1, Γ, h2, h3⟩ := algo2_limit (m := m) w0 w1 hξ hN sH posH h0 hγ hH hz (l := fun β => La ξ h β -
      min (La ξ h β) (3 / 2))
    (fun β => sub_nonneg.mpr (min_le_left _ _)) fun β x => (top_le hN β x).trans (mul_le_mul_of_nonneg_right
      (by linarith [min_le_right (La ξ h β) (3 / 2)]) (sq_nonneg _))
  refine ⟨I, h1, Γ, fun y => ⟨(h2 y).1, (h2 y).2.trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH h1 y))⟩, h3⟩
  have gh : 0 < γ * h := mul_pos hγ h0
  have e1 : exp (-(γ * h)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have a := excess_tail (ω := 3 / 2) (Λ := fun β : J → ι => La ξ h β) (pr_nonneg w0) (by norm_num) δ0 L0
  have b := La_moment (J := J) (ξ := ξ) (h := h) w0 w1 hN δ0
  have p : 0 ≤ cd δ / (3 / 2) ^ δ := div_nonneg (cd_nonneg δ0) (by positivity)
  have c : ∑ β : J → ι, pr w β * (La ξ h β - min (La ξ h β) (3 / 2)) ≤
      cd δ / (3 / 2) ^ δ * (h ^ 2 / (2 * (Fintype.card J - 1))) ^ (1 + δ) * ∑ x, w x * (‖ξ x‖ ^ 2) ^ (1 + δ) := by
    refine a.trans (le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left b p).trans (le_of_eq (by ring))))
  have d := coth_le gh
  rw [show -γ * h = -(γ * h) by ring]
  have s0 : 0 ≤ ∑ β : J → ι, pr w β * (La ξ h β - min (La ξ h β) (3 / 2)) :=
    sum_nonneg fun β _ => mul_nonneg (pr_nonneg w0 β) (sub_nonneg.mpr (min_le_left _ _))
  have t0 : 0 ≤ (1 + exp (-(γ * h))) / (1 - exp (-(γ * h))) := div_nonneg (by positivity) (by linarith)
  have f := mul_le_mul c d t0 (s0.trans c)
  exact max_le_max le_rfl (by linarith)

/-! ### What the printed quantities certify -/

/-- The amount by which the largest eigenvalue of an estimate exceeds the cut. The algorithm prints its running mean. -/
noncomputable def exc (ω : ℝ) (R : E →L[ℝ] E) : ℝ := ⨆ i, (ev R i - min (ev R i) ω)

omit [MeasurableSpace E] [BorelSpace E] in
theorem exc_nonneg (R : E →L[ℝ] E) : 0 ≤ exc ω R := Real.iSup_nonneg fun _ => sub_nonneg.mpr (min_le_left _ _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem exc_top {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (x : E) : ⟪R x, x⟫ ≤ (ω + exc ω R) * ‖x‖ ^ 2 := by
  rw [← spec sR x]
  refine diag_le _ (fun i => ?_) x
  have a : ev R i - min (ev R i) ω ≤ exc ω R := le_ciSup (f := fun i => ev R i - min (ev R i) ω) (Set.finite_range _).bddAbove i
  linarith [min_le_right (ev R i) ω]

omit [MeasurableSpace E] [BorelSpace E] in
/-- It is at most the sum of all that the cut removes. -/
theorem exc_le (R : E →L[ℝ] E) : exc ω R ≤ rem ω R := by
  refine Real.iSup_le (fun i => ?_) (rem_nonneg R)
  exact single_le_sum (f := fun i => ev R i - min (ev R i) ω) (fun i _ => sub_nonneg.mpr (min_le_left _ _)) (mem_univ i)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The sum of the eigenvalues is the trace. -/
theorem ev_sum {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) {n : Type*} [Fintype n] (b : OrthonormalBasis n ℝ E) :
    ∑ i, ev R i = ∑ j, ⟪R (b j), b j⟫ := by
  have k : ∀ j, ⟪R (b j), b j⟫ = ∑ i, ev R i * ⟪eb R i, b j⟫ ^ 2 := fun j => by rw [← spec sR (b j), diag_form]
  simp only [k]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, b.sum_sq_inner_left, (eb R).orthonormal.1 i, one_pow, mul_one]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **What the share of the cut certifies.** `R a` are symmetric estimates with the mean `Z`, the cut is `ω`, and `ℓ` is the share
of the sum of all eigenvalues that the cut removes in the mean. In every direction the noise that the factor misses is at most `ℓ
tr Z`. The mean excess of the largest eigenvalue is a smaller bound. -/
theorem printed (p0 : ∀ a, 0 ≤ μ a) (sR : ∀ a x y, ⟪R a x, y⟫ = ⟪x, R a y⟫) {Z : E →L[ℝ] E} (hZ : ∀ e, ⟪Z e, e⟫ = ∑ a,
    μ a * ⟪R a e, e⟫)
    {n : Type*} [Fintype n] (b : OrthonormalBasis n ℝ E) (tp : 0 < ∑ j, ⟪Z (b j), b j⟫) (e : E) :
    ⟪Z e, e⟫ ≤ ∑ a, μ a * ⟪cutm ω (R a) e, e⟫ + (∑ a, μ a * exc ω (R a)) * ‖e‖ ^ 2 ∧
      ∑ a, μ a * exc ω (R a) ≤ (∑ a, μ a * rem ω (R a)) / (∑ a, μ a * ∑ i, ev (R a) i) * ∑ j, ⟪Z (b j), b j⟫ := by
  constructor
  · rw [hZ, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_left (excess (sR a) (exc_nonneg (ω := ω) (R a)) (exc_top (sR a)) e) (p0 a)
    linarith
  · have t : ∑ a, μ a * ∑ i, ev (R a) i = ∑ j, ⟪Z (b j), b j⟫ := by
      simp only [hZ, fun a => ev_sum (sR a) b, mul_sum]; exact sum_comm
    rw [t, div_mul_cancel₀ _ tp.ne']
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (exc_le (R a)) (p0 a)

/-- **The certificate of the algorithm.** The step size is set by the step rule. `L` is the mean of the printed excess of the
largest eigenvalue of a half estimate over the cut `3/2`. Every stationary variance is at most `max 1.146 (1 + 0.354 L coth (γ h /
2))` times its value under the target. -/
theorem certificate (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) {γ : ℝ}
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2)
    (hr : ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ 0.4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ max 1.146 (1 + 0.354 * (∑ β : J → ι, pr w β * exc (3 / 2) (Rb ξ h β)) *
        ((1 + exp (-γ * h)) / (1 - exp (-γ * h)))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ :=
  half_num (half_batch w0 w1 hξ hN) sH posH h0 hγ hH ((half_batch w0 w1 hξ hN).rule_mean hr) (fun β => exc_nonneg _)
    fun β => exc_top ((half_batch (h := h) w0 w1 hξ hN).sym β)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The largest eigenvalue is at most the trace. -/
theorem lmax_trace {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (nR : ∀ x, 0 ≤ ⟪R x, x⟫) {n : Type*} [Fintype n]
    (b : OrthonormalBasis n ℝ E) : lmax R ≤ ∑ j, ⟪R (b j), b j⟫ := by
  rw [← ev_sum sR b]
  exact Real.iSup_le (fun i => single_le_sum (f := ev R) (fun i _ => ev_nonneg sR nR i) (mem_univ i)) (sum_nonneg fun i _ =>
      ev_nonneg sR nR i)

/-- **The step rule can be met for all scores.** It holds as soon as the total kick noise is at most `z`, so for every small `h`.
-/
theorem rule_holds (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) {z : ℝ}
    (ht : h ^ 2 / (2 * Fintype.card J) * tr w ξ ≤ z) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ z := by
  have T := half_batch (h := h) w0 w1 hξ hN
  let b := stdOrthonormalBasis ℝ E
  have k : ∀ a : (J → ι) × (J → ι), pp (pr w) a * lmax (pool (fun β : J → ι => Rb ξ h β) a) ≤
      ∑ j, pp (pr w) a * ⟪pool (fun β : J → ι => Rb ξ h β) a (b j), b j⟫ := fun a => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (lmax_trace (T.pool_sym a) (fun x => by rw [pool_form]; linarith [T.nn a.1 x, T.nn a.2 x]) b)
      (mul_nonneg (T.p0 a.1) (T.p0 a.2))
  refine (sum_le_sum fun a _ => k a).trans ?_
  rw [sum_comm]
  have e : ∀ j, ∑ a : (J → ι) × (J → ι), pp (pr w) a * ⟪pool (fun β : J → ι => Rb ξ h β) a (b j), b j⟫ =
      h ^ 2 / (2 * Fintype.card J) * ⟪Cv w ξ (b j), b j⟫ := fun j => by
    rw [T.pool_mean, half_cov w0 w1 hξ hN, real_inner_smul_left]
  simp only [e, ← mul_sum]
  rw [← KappaGauss.tr_sum b]
  exact ht

/-- **An example with tails of any weight.** The scores are `0` or `± M` with variance one, and every hypothesis of `certificate`
holds for the step `2/5` and halves of two draws. -/
theorem example_tails {M : ℝ} (hM : 1 ≤ M) :
    let w : Fin 3 → ℝ := ![1 - 1 / M ^ 2, 1 / M ^ 2 / 2, 1 / M ^ 2 / 2]
    let ξ : Fin 3 → ℝ := ![0, M, -M]
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • ξ i = 0 ∧ tr w ξ = 1 ∧
      (∀ x : ℝ, (2 / 5) ^ 2 * ⟪ContinuousLinearMap.id ℝ ℝ x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) ∧
      ∑ b : (Fin 2 → Fin 3) × (Fin 2 → Fin 3), pp (pr w) b * lmax (pool (fun β : Fin 2 → Fin 3 => Rb ξ (2 / 5) β) b) ≤ 0.4 := by
  intro w ξ
  have M0 : 0 < M ^ 2 := by positivity
  have M1 : 1 / M ^ 2 ≤ 1 := by rw [div_le_one M0]; nlinarith
  have M2 : 0 ≤ 1 / M ^ 2 := by positivity
  have w0 : ∀ i, 0 ≤ w i := fun i => by
    fin_cases i
    · change 0 ≤ 1 - 1 / M ^ 2; linarith
    · change 0 ≤ 1 / M ^ 2 / 2; linarith
    · change 0 ≤ 1 / M ^ 2 / 2; linarith
  have w1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
  have hξ : ∑ i, w i • ξ i = 0 := by simp [w, ξ, Fin.sum_univ_three]
  have t : tr w ξ = 1 := by
    have : tr w ξ = 1 / M ^ 2 * M ^ 2 := by simp [tr, w, ξ, Fin.sum_univ_three]; ring
    rw [this, one_div_mul_cancel M0.ne']
  refine ⟨w0, w1, hξ, t, fun x => ?_, rule_holds w0 w1 hξ (by simp) (by rw [t]; norm_num)⟩
  change (2 / 5) ^ 2 * ⟪x, x⟫ ≤ _
  rw [real_inner_self_eq_norm_sq]; norm_num

end moments

/-! ### The exact variance in one dimension -/

section exact

open DampCov DampLimit NoiseLimit CutSharp

/-- **Convergence to an exact solution** of the equation for the stationary second moments. -/
theorem exact_moments {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E]
    {B : Type*} [Fintype B] {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q : ℝ}
    (S : Step p K A H J V h c s q) (s0 : 0 < s) (hn : ∑ b, p b • n b = 0)
    (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) {Γ : E × E → ℝ} (cΓ : Continuous Γ) (sΓ : ∀ (t : ℝ) z,
        Γ (t • z) = t ^ 2 * Γ z)
    (hΓ : ∀ z, Γ z = Op p K H h c Γ z + Nz (fun e => ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) h c s z) {X : Measure (E × E)}
        (hX : Fin2 m X) :
    ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, |∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k - Γ z| ≤ C * γ ^ k * Gs J V z := by
  obtain ⟨γ, γ0, γ1, hγ⟩ := two_steps S s0 hχ
  have G0 := S.Gs_nonneg
  obtain ⟨D, D0, hD⟩ := quad_bound S (second_cont hX) fun t z => by
    simp only [lin_smul, mul_pow]; exact integral_const_mul _ _
  obtain ⟨a₁, a10, h1⟩ := quad_bound S cΓ sΓ
  obtain ⟨a₂, a20, h2⟩ := quad_bound S (F := fun z => ∑ b, p b * (h * ⟪ee h c z, n b⟫) ^ 2) (by unfold ee; fun_prop) fun t z => by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have : ee h c (t • z) = t • ee h c z := by
      change (h / 2) • (t • z.1) + c • (t • z.2) = t • ((h / 2) • z.1 + c • z.2); module
    rw [this, real_inner_smul_left]; ring
  have ls : ∀ k, law p K H n m h c s X (k + 1) = nxt p K H n m h c s (law p K H n m h c s X k) :=
      fun k => Function.iterate_succ_apply' _ _ _
  have f2 : ∀ k, Fin2 m (law p K H n m h c s X k) := fun k => by
    induction k with
    | zero => exact hX
    | succ k ih => rw [ls]; exact (moments S hn ih).1
  have b1 : ∀ z, a₁ * Gs J V z ≤ (a₁ + a₂) * Gs J V z := fun z => mul_le_mul_of_nonneg_right (by linarith) (G0 z)
  have b2 : ∀ z, a₂ * Gs J V z ≤ (a₁ + a₂) * Gs J V z := fun z => mul_le_mul_of_nonneg_right (by linarith) (G0 z)
  refine DampLimit.converge_of_fixed S hχ γ0 γ1 hγ hΓ (a := a₁ + a₂) (by linarith) (fun z => (h1 z).trans (b1 z))
    (u := fun k z => ∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k)
    (l := fun k z => ∫ w, lin m z w ∂law p K H n m h c s X k) (r := fun b z => h * ⟪ee h c z, n b⟫) D0
    (fun z => ((le_abs_self _).trans (h2 z)).trans (b2 z)) hD
    (fun z => (mean_sq_le hX z).trans ((le_abs_self _).trans (hD z))) (fun k z => ?_) fun k z => ?_
  · simp only [ls]; exact (moments S hn (f2 k)).2.1 z
  · simp only [ls]; exact (moments S hn (f2 k)).2.2 z

/-- The denominator of the stationary moments. -/
noncomputable def dn (h c k₁ k₂ : ℝ) : ℝ := 4 - h ^ 2 - c * h ^ 2 + c * (1 + c) * h ^ 2 * k₁ - 4 * c ^ 2 * k₂

/-- **The stationary variance of the position** on the standard Gaussian in one dimension. The factor has the moments `k₁` and
`k₂`, and the kick noise has the variance `Z`. -/
noncomputable def va (h c k₁ k₂ Z : ℝ) : ℝ :=
  (Z * ((1 + c) * (1 + c * k₁) - c * h ^ 2) + (1 - c) / 4 * (c * h ^ 4 * k₁ - 4 * c * h ^ 2 * k₁ - 4 * c * h ^ 2 * k₂ +
      4 * c * k₁ * k₂ +
    4 * c * k₁ + 8 * c * k₂ + h ^ 4 - 4 * h ^ 2 * k₁ - 4 * h ^ 2 + 8 * k₁ + 4 * k₂ + 4)) / dn h c k₁ k₂

/-- The stationary covariance of position and velocity. -/
noncomputable def vb (h c k₁ k₂ Z : ℝ) : ℝ := c * h * (1 - c) * (2 * Z - h ^ 2 * k₁ + h ^ 2 + 2 * k₂ - 2) / (2 * dn h c k₁ k₂)

/-- The stationary variance of the velocity. -/
noncomputable def vd (h c k₁ k₂ Z : ℝ) : ℝ :=
  (4 * c ^ 2 * Z + (1 - c) * (c * h ^ 2 * k₁ - 2 * c * h ^ 2 + 4 * c - h ^ 2 + 4)) / dn h c k₁ k₂

theorem dn_pos {h c k₁ k₂ : ℝ} (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (c1 : c < 1) (k0 : 0 ≤ k₁) (k1 : k₁ ≤ 1) (k2 : k₂ ≤ k₁) : 0 <
    dn h c k₁ k₂ := by
  have a : 4 * c ^ 2 * k₂ ≤ 4 * c ^ 2 * k₁ := by gcongr
  have b : 0 < 4 - (1 + c) * h ^ 2 := by nlinarith [sq_nonneg h]
  have e : 0 < 4 - (1 + c) * h ^ 2 + (c * (1 + c) * h ^ 2 - 4 * c ^ 2) := by
    have : 4 - (1 + c) * h ^ 2 + (c * (1 + c) * h ^ 2 - 4 * c ^ 2) = (1 - c) * (1 + c) * (4 - h ^ 2) := by ring
    rw [this]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have f : 0 < 4 - (1 + c) * h ^ 2 + (c * (1 + c) * h ^ 2 - 4 * c ^ 2) * k₁ := by
    have : 4 - (1 + c) * h ^ 2 + (c * (1 + c) * h ^ 2 - 4 * c ^ 2) * k₁ =
        (1 - k₁) * (4 - (1 + c) * h ^ 2) + k₁ * (4 - (1 + c) * h ^ 2 + (c * (1 + c) * h ^ 2 - 4 * c ^ 2)) := by ring
    rw [this]
    rcases k0.eq_or_lt with k | k
    · rw [← k]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) b.le) (mul_pos k e)
  unfold dn; linarith

/-- The equation for the stationary second moments. -/
theorem stationary {h c k₁ k₂ Z : ℝ} (d : dn h c k₁ k₂ ≠ 0) (x y : ℝ) :
    let e := h / 2 * x + c * y
    let u := x - h * e
    let v := h / 2 * x - h ^ 2 / 2 * e
    va h c k₁ k₂ Z * u ^ 2 + 2 * vb h c k₁ k₂ Z * u * v + vd h c k₁ k₂ Z * v ^ 2 +
      k₁ * (2 * vb h c k₁ k₂ Z * u * e + 2 * vd h c k₁ k₂ Z * v * e) + k₂ * (vd h c k₁ k₂ Z * e ^ 2) +
          (Z * e ^ 2 + (1 - c ^ 2) * y ^ 2) =
      va h c k₁ k₂ Z * x ^ 2 + 2 * vb h c k₁ k₂ Z * x * y + vd h c k₁ k₂ Z * y ^ 2 := by
  intro e u v
  simp only [e, u, v, va, vb, vd]
  field_simp
  unfold dn
  ring

theorem ip (x y : ℝ) : ⟪x, y⟫ = x * y := by rw [RCLike.inner_apply, conj_trivial, mul_comm]

variable {B : Type*} [Fintype B] {p r n : B → ℝ} {h c s m : ℝ}

/-- **The exact variance.** The chain has the standard Gaussian in one dimension as its target, the random factor `r b` in `[0,
1]` and the error `n b` of the score. From every start with finite second moments the variance of the position converges to `va`.
-/
theorem variance (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (r0 : ∀ b, 0 ≤ r b) (r1 : ∀ b, r b ≤ 1) (hn : ∑ b, p b * n b = 0)
    (h0 : 0 < h) (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) {X : Measure (ℝ × ℝ)} (hX : Fin2 m X) :
    Tendsto (fun k => ∫ w, (w.1 - m) ^ 2 ∂law p (fun b => r b • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) n m h c
        s X k) atTop
      (𝓝 (va h c (∑ b, p b * r b) (∑ b, p b * r b ^ 2) (∑ b, p b * (h * n b) ^ 2))) := by
  obtain ⟨k₁, hk1⟩ : ∃ k, k = ∑ b, p b * r b := ⟨_, rfl⟩
  obtain ⟨k₂, hk2⟩ : ∃ k, k = ∑ b, p b * r b ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ b, p b * (h * n b) ^ 2 := ⟨_, rfl⟩
  rw [← hk1, ← hk2, ← hZ]
  have a0 : 0 ≤ k₁ := by rw [hk1]; exact sum_nonneg fun b _ => mul_nonneg (p0 b) (r0 b)
  have a1 : k₁ ≤ 1 := by
    rw [hk1, ← p1]; exact sum_le_sum fun b _ => mul_le_of_le_one_right (p0 b) (r1 b)
  have a2 : k₂ ≤ k₁ := by
    rw [hk1, hk2]
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (p0 b)
    nlinarith [r0 b, r1 b]
  have c1 : c < 1 := by nlinarith [sq_nonneg s, pow_pos s0 2]
  have d := dn_pos h2 c0 c1 a0 a1 a2
  have s2 : s ^ 2 = 1 - c ^ 2 := by linarith
  -- the data of a step
  obtain ⟨J, V, S⟩ := mk (E := ℝ) (s := s) (c := c) (p := p) (H := ContinuousLinearMap.id ℝ ℝ) (h := h)
      (q := 2 * (1 - k₁) + h ^ 2)
    (Zb := fun b => (2 * (1 - r b)) • ContinuousLinearMap.id ℝ ℝ) (Z := (2 * (1 - k₁)) • ContinuousLinearMap.id ℝ ℝ) p0 p1
        (fun x y => rfl)
    (fun x hx => by change 0 < ⟪x, x⟫; exact real_inner_self_pos.mpr hx) h0 cs1 (fun e => by
      change ∑ b, p b * (2 * (1 - r b) * e) = 2 * (1 - k₁) * e
      have : ∀ b, p b * (2 * (1 - r b) * e) = 2 * e * (p b - p b * r b) := fun b => by ring
      simp only [this, ← mul_sum, sum_sub_distrib]
      rw [p1, ← hk1]; ring) (fun b x y => by
      change ⟪2 * (1 - r b) * x, y⟫ = ⟪x, 2 * (1 - r b) * y⟫
      rw [ip, ip]; ring) (fun e => by
      change 0 ≤ ⟪2 * (1 - k₁) * e, e⟫
      rw [ip]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - k₁) (sq_nonneg e)]) (by nlinarith [pow_pos h0 2]) (fun x => by
      change ⟪2 * (1 - k₁) * x, x⟫ + h ^ 2 * ⟪x, x⟫ ≤ _
      rw [ip, ip, Real.norm_eq_abs, sq_abs]; exact le_of_eq (by ring)) (by linarith)
  have Ke : (fun b => ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • ((2 * (1 - r b)) • ContinuousLinearMap.id ℝ ℝ)) =
      fun b => r b • ContinuousLinearMap.id ℝ ℝ := by
    funext b; ext; simp
  have Ae : ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • ((2 * (1 - k₁)) • ContinuousLinearMap.id ℝ ℝ) =
      k₁ • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp
  rw [Ke, Ae] at S
  have chi_e : ∀ e : ℝ, chi p (fun b => r b • ContinuousLinearMap.id ℝ ℝ) (k₁ • ContinuousLinearMap.id ℝ ℝ) e =
      (k₂ - k₁ ^ 2) * e ^ 2 := fun e => by
    change ∑ b, p b * ‖r b * e - k₁ * e‖ ^ 2 = _
    have : ∀ b, p b * ‖r b * e - k₁ * e‖ ^ 2 = e ^ 2 * (p b * r b ^ 2 - 2 * k₁ * (p b * r b) + k₁ ^ 2 * p b) := fun b => by
      rw [Real.norm_eq_abs, sq_abs]; ring
    simp only [this, ← mul_sum, sum_add_distrib, sum_sub_distrib]
    rw [p1, ← hk1, ← hk2]; ring
  have hχ : ∀ e : ℝ, 0 ≤ 2 * ⟪e - (k₁ • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) e, e⟫ -
      chi p (fun b => r b • ContinuousLinearMap.id ℝ ℝ) (k₁ • ContinuousLinearMap.id ℝ ℝ) e /
          (1 - (2 * (1 - k₁) + h ^ 2) / 4) := fun e => by
    rw [chi_e]
    change 0 ≤ 2 * ⟪e - k₁ * e, e⟫ - _
    have u : 0 < 1 - (2 * (1 - k₁) + h ^ 2) / 4 := by linarith
    rw [ip, sub_nonneg, div_le_iff₀ u]
    have v : k₂ - k₁ ^ 2 ≤ 2 * (1 - k₁) * (1 - (2 * (1 - k₁) + h ^ 2) / 4) := by nlinarith
    calc _ ≤ 2 * (1 - k₁) * (1 - (2 * (1 - k₁) + h ^ 2) / 4) * e ^ 2 := mul_le_mul_of_nonneg_right v (sq_nonneg e)
      _ = _ := by ring
  have hn' : ∑ b, p b • n b = 0 := hn
  let Γ : ℝ × ℝ → ℝ := fun z => va h c k₁ k₂ Z * z.1 ^ 2 + 2 * vb h c k₁ k₂ Z * z.1 * z.2 + vd h c k₁ k₂ Z * z.2 ^ 2
  obtain ⟨C, γ, C0, γ0, γ1, hC⟩ := exact_moments (m := m) (n := n) S s0 hn' hχ (Γ := Γ) (by fun_prop) (fun t z => by
      simp only [Γ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) (fun z => by
      obtain ⟨x, y⟩ := z
      have st := stationary (Z := Z) d.ne' x y
      obtain ⟨e, he⟩ : ∃ e, e = h / 2 * x + c * y := ⟨_, rfl⟩
      simp only [← he] at st
      have e1 : ee h c ((x, y) : ℝ × ℝ) = e := by rw [he]; rfl
      have e2 : ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 = Z * e ^ 2 := by
        rw [hZ, sum_mul]; exact sum_congr rfl fun b _ => by rw [ip]; ring
      have e3 : ∀ b, T (ContinuousLinearMap.id ℝ ℝ) h c (r b • ContinuousLinearMap.id ℝ ℝ) ((x, y) : ℝ × ℝ) =
          (x - h * e, h / 2 * x + r b * e - h ^ 2 / 2 * e) := fun b => by rw [he]; rfl
      simp only [Nz, Op, e1, e2, e3, Γ, Real.norm_eq_abs, sq_abs, s2]
      rw [← st]
      have e4 : ∀ b, p b * (va h c k₁ k₂ Z * (x - h * e) ^ 2 + 2 * vb h c k₁ k₂ Z * (x - h * e) * (h / 2 * x + r b * e -
          h ^ 2 / 2 * e) +
          vd h c k₁ k₂ Z * (h / 2 * x + r b * e - h ^ 2 / 2 * e) ^ 2) =
          (va h c k₁ k₂ Z * (x - h * e) ^ 2 + 2 * vb h c k₁ k₂ Z * (x - h * e) * (h / 2 * x - h ^ 2 / 2 * e) +
            vd h c k₁ k₂ Z * (h / 2 * x - h ^ 2 / 2 * e) ^ 2) * p b +
          (2 * vb h c k₁ k₂ Z * (x - h * e) * e + 2 * vd h c k₁ k₂ Z * (h / 2 * x - h ^ 2 / 2 * e) * e) * (p b * r b) +
          vd h c k₁ k₂ Z * e ^ 2 * (p b * r b ^ 2) := fun b => by ring
      simp only [e4, sum_add_distrib, ← mul_sum]
      rw [p1, ← hk1, ← hk2]; ring) hX
  have G : Γ (1, 0) = va h c k₁ k₂ Z := by simp only [Γ]; ring
  rw [← G]
  have b : ∀ k, |∫ w, (w.1 - m) ^ 2 ∂law p (fun b => r b • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) n m h c s X
      k - Γ (1, 0)| ≤
      C * γ ^ k * Gs J V (1, 0) := fun k => by
    have := hC k (1, 0)
    have e : ∀ w : ℝ × ℝ, lin m ((1, 0) : ℝ × ℝ) w = w.1 - m := fun w => by unfold lin; rw [ip, ip]; simp
    simp only [e] at this
    exact this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun k => C * γ ^ k * Gs J V ((1, 0) : ℝ × ℝ)) (fun k => norm_nonneg _) b ?_
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one γ0.le γ1).const_mul C).mul_const (Gs J V ((1, 0) : ℝ × ℝ))
  rwa [mul_zero, zero_mul] at this

end exact

/-! ### No rule from the batch alone is accurate for all scores -/

section rule

open BatchVar NoiseLimit

variable {h c k Z : ℝ}

theorem noise_free (k : ℝ) : va h c k (k ^ 2) Z =
    (Z * ((1 + c) * (1 + c * k) - c * h ^ 2) + (1 - c) / 4 * ((1 + c * k) * (2 * (1 + k) - h ^ 2) ^ 2)) / dn h c k (k ^ 2) := by
  unfold va; congr 1; ring

theorem noise_free_pos (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (c1 : c < 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) : 0 < va h c k (k ^ 2) 0 := by
  have d := dn_pos h2 c0 c1 k0 k1 (by nlinarith : k ^ 2 ≤ k)
  rw [noise_free, zero_mul, zero_add]
  have a : 0 < 2 * (1 + k) - h ^ 2 := by linarith
  have b : 0 < 1 - c := by linarith
  positivity

/-- **Noise that the factor does not see** raises the variance by at least the factor `1 + (Z / 4) (1 + c) / (1 - c)`. -/
theorem unseen (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (c1 : c < 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) (Z0 : 0 ≤ Z) :
    (1 + Z / 4 * ((1 + c) / (1 - c))) * va h c k (k ^ 2) 0 ≤ va h c k (k ^ 2) Z := by
  have d := dn_pos h2 c0 c1 k0 k1 (by nlinarith : k ^ 2 ≤ k)
  have b : 0 < 1 - c := by linarith
  rw [noise_free, noise_free, zero_mul, zero_add, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ d.le
  have e : (1 + Z / 4 * ((1 + c) / (1 - c))) * ((1 - c) / 4 * ((1 + c * k) * (2 * (1 + k) - h ^ 2) ^ 2)) =
      Z / 16 * ((1 + c) * (1 + c * k) * (2 * (1 + k) - h ^ 2) ^ 2) + (1 - c) / 4 * ((1 + c * k) * (2 * (1 + k) - h ^ 2) ^ 2) := by
    field_simp; ring
  rw [e]
  obtain ⟨u, hu⟩ : ∃ u, u = h ^ 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  rw [← hu] at h2 ⊢
  have ck : 0 ≤ c * k := mul_nonneg c0 k0
  -- the bound is linear in `u` after division by `u`
  have g1 : 0 ≤ (1 + c) * (1 + c * k) * (4 * (1 + k) - u) - 4 * c * (1 + k) ^ 2 := by
    have : (1 + c) * (1 + c * k) * (4 * (1 + k) - u) - 4 * c * (1 + k) ^ 2 =
        (1 + c) * (1 + c * k) * (2 * (1 + k) - u) + 2 * (1 + k) * ((1 - c) * (1 - c * k)) := by ring
    rw [this]
    have l : 0 ≤ 1 - c * k := by nlinarith
    have : 0 ≤ 2 * (1 + k) - u := by linarith
    positivity
  have g2 : (1 + c) * (1 + c * k) * (2 * (1 + k) - u) ^ 2 ≤ 4 * (1 + k) ^ 2 * ((1 + c) * (1 + c * k) - c * u) := by
    have := mul_nonneg u0 g1
    linarith [this, (by ring : 4 * (1 + k) ^ 2 * ((1 + c) * (1 + c * k) - c * u) - (1 + c) * (1 + c * k) * (2 * (1 + k) - u) ^ 2 =
      u * ((1 + c) * (1 + c * k) * (4 * (1 + k) - u) - 4 * c * (1 + k) ^ 2))]
  have g3 : 0 ≤ (1 + c) * (1 + c * k) - c * u := by nlinarith
  have g4 : 4 * (1 + k) ^ 2 * ((1 + c) * (1 + c * k) - c * u) ≤ 16 * ((1 + c) * (1 + c * k) - c * u) :=
    mul_le_mul_of_nonneg_right (by nlinarith) g3
  have := mul_le_mul_of_nonneg_left (g2.trans g4) (by positivity : 0 ≤ Z / 16)
  linarith

/-- Scores that are `0` or `± M`, and their probabilities. -/
def sc (M : ℝ) : Fin 3 → ℝ := ![0, M, -M]
noncomputable def wt (p : ℝ) : Fin 3 → ℝ := ![1 - p, p / 2, p / 2]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The chain on the standard Gaussian in one dimension with the factor `f` of the errors of the scores in the batch. -/
noncomputable def ch (f : (J → ℝ) → ℝ) (w ξ : Fin 3 → ℝ) (m h c s : ℝ) (X : Measure (ℝ × ℝ)) (k : ℕ) : Measure (ℝ × ℝ) :=
  law (pr w) (fun β : J → Fin 3 => f (fun j => ξ (β j)) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (av ξ) m h c s X k

/-- The chance that a batch has a score with an error. -/
noncomputable def loud (J : Type*) [Fintype J] [DecidableEq J] (w ξ : Fin 3 → ℝ) : ℝ :=
  ∑ β : J → Fin 3, pr w β * if ∀ j, ξ (β j) = 0 then (0 : ℝ) else 1

theorem wt_nonneg {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (i : Fin 3) : 0 ≤ wt p i := by
  fin_cases i <;> simp [wt] <;> linarith

theorem wt_sum (p : ℝ) : ∑ i, wt p i = 1 := by simp [wt, Fin.sum_univ_three]; ring

theorem loud_le {p M : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : loud J (wt p) (sc M) ≤ Fintype.card J * p := by
  have a : ∀ β : J → Fin 3, (if ∀ j, sc M (β j) = 0 then (0 : ℝ) else 1) ≤ ∑ j, if β j = 0 then (0 : ℝ) else 1 := fun β => by
    split_ifs with k
    · exact sum_nonneg fun j _ => by split_ifs <;> norm_num
    · push Not at k
      obtain ⟨j, hj⟩ := k
      have : β j ≠ 0 := fun h => hj (by rw [h]; rfl)
      calc (1 : ℝ) = if β j = 0 then (0 : ℝ) else 1 := by rw [if_neg this]
        _ ≤ _ := single_le_sum (f := fun j => if β j = 0 then (0 : ℝ) else 1) (fun i _ => by split_ifs <;> norm_num) (mem_univ j)
  have b := Ex_mono (w := wt p) (wt_nonneg p0 p1) a
  rw [Ex_sum] at b
  simp only [fun j : J => Ex_single (wt_sum p) j fun x => if x = 0 then (0 : ℝ) else 1] at b
  refine b.trans (le_of_eq ?_)
  simp [wt, Fin.sum_univ_three]

/-- The mean of a function of the factor is close to its value for scores without errors. -/
theorem near (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {p M : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    |∑ β : J → Fin 3, pr (wt p) β * f (fun j => sc M (β j)) - f 0| ≤ Fintype.card J * p := by
  have w0 := wt_nonneg p0 p1
  have a : ∑ β : J → Fin 3, pr (wt p) β * f (fun j => sc M (β j)) - f 0 =
      ∑ β : J → Fin 3, pr (wt p) β * (f (fun j => sc M (β j)) - f 0) := by
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, pr_sum (wt_sum p), one_mul]
  rw [a]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun β _ => ?_) (loud_le (J := J) (M := M) p0 p1))
  rw [abs_mul, abs_of_nonneg (pr_nonneg w0 β)]
  refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg w0 β)
  split_ifs with k
  · rw [show (fun j => sc M (β j)) = 0 from funext k, sub_self, abs_zero]
  · rw [abs_le]; constructor <;> linarith [f0 fun j => sc M (β j), f1 fun j => sc M (β j), f0 0, f1 0]

theorem va_cont {x : ℝ × ℝ} (d : dn h c x.1 x.2 ≠ 0) : ContinuousAt (fun q : ℝ × ℝ => va h c q.1 q.2 Z) x := by
  have a : Continuous fun q : ℝ × ℝ => Z * ((1 + c) * (1 + c * q.1) - c * h ^ 2) + (1 - c) / 4 * (c * h ^ 4 * q.1 -
      4 * c * h ^ 2 * q.1 -
      4 * c * h ^ 2 * q.2 + 4 * c * q.1 * q.2 + 4 * c * q.1 + 8 * c * q.2 + h ^ 4 - 4 * h ^ 2 * q.1 - 4 * h ^ 2 + 8 * q.1 +
          4 * q.2 + 4) := by
    fun_prop
  have b : Continuous fun q : ℝ × ℝ => dn h c q.1 q.2 := by unfold dn; fun_prop
  exact a.continuousAt.div b.continuousAt d

/-- The variance that the rule has without noise. -/
theorem silent (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {w : Fin 3 → ℝ} (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) {s m : ℝ}
    (h0 : 0 < h) (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) {X : Measure (ℝ × ℝ)} (hX : Fin2 m X) :
    Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w 0 m h c s X k) atTop (𝓝 (va h c (f 0) (f 0 ^ 2) 0)) := by
  have e0 : ∀ β : J → Fin 3, av (0 : Fin 3 → ℝ) β = 0 := fun β => by simp [av]
  have t := variance (p := pr (J := J) w) (r := fun β => f fun j => (0 : Fin 3 → ℝ) (β j)) (n := av (0 : Fin 3 → ℝ))
      (pr_nonneg w0) (pr_sum w1)
    (fun β => f0 _) (fun β => f1 _) (by simp [e0]) h0 h2 c0 cs1 s0 hX
  have z : ∀ β : J → Fin 3, (fun j => (0 : Fin 3 → ℝ) (β j)) = 0 := fun β => rfl
  have a1 : ∑ β : J → Fin 3, pr w β * f (fun j => (0 : Fin 3 → ℝ) (β j)) = f 0 := by
    simp only [z]; rw [← sum_mul, pr_sum w1, one_mul]
  have a2 : ∑ β : J → Fin 3, pr w β * f (fun j => (0 : Fin 3 → ℝ) (β j)) ^ 2 = f 0 ^ 2 := by
    simp only [z]; rw [← sum_mul, pr_sum w1, one_mul]
  have a3 : ∑ β : J → Fin 3, pr w β * (h * av (0 : Fin 3 → ℝ) β) ^ 2 = 0 := by simp [e0]
  rw [a1, a2, a3] at t
  exact t

/-- The variance that the rule has with noise. -/
theorem noisy [Nonempty J] (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {w ξ : Fin 3 → ℝ} (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1)
    (hξ : ∑ i, w i * ξ i = 0) (v0 : h ^ 2 / Fintype.card J * ∑ i, w i * ξ i ^ 2 = Z) {s m : ℝ}
    (h0 : 0 < h) (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) {X : Measure (ℝ × ℝ)} (hX : Fin2 m X) :
    Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w ξ m h c s X k) atTop
      (𝓝 (va h c (∑ β : J → Fin 3, pr w β * f (fun j => ξ (β j))) (∑ β : J → Fin 3, pr w β * f (fun j => ξ (β j)) ^ 2) Z)) := by
  have hs : ∑ i, w i • ξ i = 0 := hξ
  have t := variance (p := pr (J := J) w) (r := fun β => f fun j => ξ (β j)) (n := av ξ) (pr_nonneg w0) (pr_sum w1)
    (fun β => f0 _) (fun β => f1 _) (av_mean w1 hs) h0 h2 c0 cs1 s0 hX
  have cv := cov (J := J) w1 hs Fintype.card_pos h (1 : ℝ)
  rw [real_inner_smul_left, Cv_form] at cv
  simp only [ip, mul_one, one_mul] at cv
  rw [← cv, v0] at t
  exact t

/-- Errors that are rare enough change the variance as if the factor did not see them. -/
theorem rare [Nonempty J] (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (c1 : c < 1)
    (Z0 : 0 ≤ Z)
    {ε : ℝ} (ε0 : 0 < ε) (K₀ : ℕ) (M : ℝ → ℝ) :
    ∃ p, 0 < p ∧ p < 1 ∧ K₀ * loud J (wt p) (sc (M p)) ≤ ε ∧ (1 + Z / 4 * ((1 + c) / (1 - c)) - ε) * va h c (f 0) (f 0 ^ 2) 0 ≤
      va h c (∑ β : J → Fin 3, pr (wt p) β * f (fun j => sc (M p) (β j))) (∑ β : J → Fin 3, pr (wt p) β * f
          (fun j => sc (M p) (β j)) ^ 2) Z := by
  have B0 : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have V0 := noise_free_pos h2 c0 c1 (f0 0) (f1 0)
  have un := unseen h2 c0 c1 (f0 0) (f1 0) Z0
  have dp := dn_pos h2 c0 c1 (f0 0) (f1 0) (by nlinarith [f0 0, f1 0] : f 0 ^ 2 ≤ f 0)
  have tp : Tendsto (fun p : ℝ => (Fintype.card J : ℝ) * p) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun p : ℝ => (Fintype.card J : ℝ) * p) (𝓝 0) (𝓝 (Fintype.card J * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with p hp using hp
  have t1 : Tendsto (fun p => ∑ β : J → Fin 3, pr (wt p) β * f (fun j => sc (M p) (β j))) (𝓝[>] 0) (𝓝 (f 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (small.mono fun p hp => near f f0 f1 hp.1.le hp.2.le) tp
  have t2 : Tendsto (fun p => ∑ β : J → Fin 3, pr (wt p) β * f (fun j => sc (M p) (β j)) ^ 2) (𝓝[>] 0) (𝓝 (f 0 ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (small.mono fun p hp =>
      near (fun g => f g ^ 2) (fun g => sq_nonneg _) (fun g => pow_le_one₀ (f0 g) (f1 g)) hp.1.le hp.2.le) tp
  have t3 := (va_cont (Z := Z) (x := (f 0, f 0 ^ 2)) dp.ne').tendsto.comp (t1.prodMk_nhds t2)
  have good := t3.eventually_const_lt (u := (1 + Z / 4 * ((1 + c) / (1 - c)) - ε) * va h c (f 0) (f 0 ^ 2) 0)
      (by linarith [mul_pos ε0 V0])
  have seldom : ∀ᶠ p : ℝ in 𝓝[>] 0, (Fintype.card J : ℝ) * p < ε / (K₀ + 1) := tp.eventually_lt_const (by positivity)
  obtain ⟨p, ⟨p0, p1⟩, g, q⟩ := (small.and (good.and seldom)).exists
  refine ⟨p, p0, p1, ?_, g.le⟩
  have a := loud_le (J := J) (M := M p) p0.le p1.le
  have b : (K₀ : ℝ) * (ε / (K₀ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) K₀]
  exact (mul_le_mul_of_nonneg_left (a.trans q.le) (Nat.cast_nonneg _)).trans b

/-- **No factor that is computed from the batch alone is accurate for all scores.** Let `f` be any rule with values in `[0, 1]`,
and let the variance `Z` of the kick noise be given. There are scores with this variance, of three values, such that the
stationary variance `V` of the rule is at least `1 + (Z / 4) (1 + c) / (1 - c) - ε` times the variance `V₀` that the same rule has
without noise. The chance that one of `K₀` batches shows an error is at most `ε`, so that nothing printed in `K₀` steps reveals
it. -/
theorem no_rule [Nonempty J] (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {s m ε : ℝ} (h0 : 0 < h) (h2 : h ^ 2 < 2)
    (c0 : 0 ≤ c)
    (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (Z0 : 0 < Z) (ε0 : 0 < ε) (K₀ : ℕ) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧ h ^ 2 / Fintype.card J * ∑ i, w i * ξ i ^ 2 = Z ∧
      K₀ * loud J w ξ ≤ ε ∧ ∃ V₀ V : ℝ, 0 < V₀ ∧ (1 + Z / 4 * ((1 + c) / (1 - c)) - ε) * V₀ ≤ V ∧
        (∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w 0 m h c s X k) atTop (𝓝 V₀)) ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w ξ m h c s X k) atTop (𝓝 V) := by
  have c1 : c < 1 := by nlinarith [sq_nonneg s, pow_pos s0 2]
  have B0 : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun p => √(Z * Fintype.card J / (h ^ 2 * p)) := ⟨_, rfl⟩
  obtain ⟨p, p0, p1, q, g⟩ := rare (J := J) f f0 f1 h2 c0 c1 Z0.le ε0 K₀ M
  have M2 : M p ^ 2 = Z * Fintype.card J / (h ^ 2 * p) := by rw [hM]; exact sq_sqrt (by positivity)
  have m0 : ∑ i, wt p i * sc (M p) i = 0 := by simp [wt, sc, Fin.sum_univ_three]
  have v0 : h ^ 2 / Fintype.card J * ∑ i, wt p i * sc (M p) i ^ 2 = Z := by
    have : ∑ i, wt p i * sc (M p) i ^ 2 = p * M p ^ 2 := by simp [wt, sc, Fin.sum_univ_three]; ring
    rw [this, M2]; field_simp
  exact ⟨wt p, sc (M p), wt_nonneg p0.le p1.le, wt_sum p, m0, v0, q, _, _, noise_free_pos h2 c0 c1 (f0 0) (f1 0), g,
    fun X hX => silent f f0 f1 (wt_nonneg p0.le p1.le) (wt_sum p) h0 h2 c0 cs1 s0 hX,
    fun X hX => noisy f f0 f1 (wt_nonneg p0.le p1.le) (wt_sum p) m0 v0 h0 h2 c0 cs1 s0 hX⟩

theorem den_ge {k₁ k₂ : ℝ} (h2 : h ^ 2 ≤ 1) (c0 : 0 ≤ c) (c1 : c < 1) (a0 : 0 ≤ k₁) (a1 : k₁ ≤ 1) (b1 : k₂ ≤ k₁) :
    2 * (1 - c) ≤ dn h c k₁ k₂ := by
  have u0 := sq_nonneg h
  have e : dn h c k₁ k₂ = (1 - k₁) * (4 - (1 + c) * h ^ 2) + k₁ * ((1 - c) * ((1 + c) * (4 - h ^ 2))) + 4 * c ^ 2 *
      (k₁ - k₂) := by
    unfold dn; ring
  have cu : c * h ^ 2 ≤ c := mul_le_of_le_one_right c0 h2
  have cu0 : 0 ≤ c * h ^ 2 := mul_nonneg c0 u0
  have m1 : 2 * (1 - c) ≤ 4 - (1 + c) * h ^ 2 := by linarith [(by ring : (1 + c) * h ^ 2 = h ^ 2 + c * h ^ 2)]
  have m0 : 2 ≤ (1 + c) * (4 - h ^ 2) := by linarith [(by ring : (1 + c) * (4 - h ^ 2) = 4 - h ^ 2 + 4 * c - c * h ^ 2)]
  have m2 : 2 * (1 - c) ≤ (1 - c) * ((1 + c) * (4 - h ^ 2)) := by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left m0 (by linarith)
  have m3 : 0 ≤ 4 * c ^ 2 * (k₁ - k₂) := mul_nonneg (by positivity) (by linarith)
  have m4 := mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ 1 - k₁)
  have m5 := mul_le_mul_of_nonneg_left m2 a0
  rw [e]; linarith

theorem den_le {k₁ k₂ η : ℝ} (h2 : h ^ 2 ≤ 1) (c0 : 0 ≤ c) (c1 : c < 1) (e1 : |k₁ - k| ≤ η) (e2 : |k₂ - k ^ 2| ≤ η) :
    dn h c k₁ k₂ ≤ dn h c k (k ^ 2) + 6 * η := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans e1
  obtain ⟨p1, p2⟩ := abs_le.mp e1
  obtain ⟨q1, q2⟩ := abs_le.mp e2
  have e : dn h c k₁ k₂ - dn h c k (k ^ 2) = c * (1 + c) * h ^ 2 * (k₁ - k) - 4 * c ^ 2 * (k₂ - k ^ 2) := by unfold dn; ring
  have m1 : 0 ≤ c * (1 + c) * h ^ 2 := by positivity
  have m0 : c * (1 + c) ≤ 2 := by nlinarith
  have m2 : c * (1 + c) * h ^ 2 ≤ 2 := (mul_le_of_le_one_right (by positivity) h2).trans m0
  have m3 : 4 * c ^ 2 ≤ 4 := by nlinarith
  have m4 : c * (1 + c) * h ^ 2 * (k₁ - k) ≤ 2 * η := (mul_le_mul_of_nonneg_left p2 m1).trans (mul_le_mul_of_nonneg_right m2 η0)
  have m5 : 4 * c ^ 2 * (k ^ 2 - k₂) ≤ 4 * η :=
    (mul_le_mul_of_nonneg_left (by linarith : k ^ 2 - k₂ ≤ η) (by positivity)).trans (mul_le_mul_of_nonneg_right m3 η0)
  linarith

/-- The part of the numerator that does not come from the kick noise. -/
theorem num_ge {k₁ k₂ η : ℝ} (h2 : h ^ 2 ≤ 1) (c0 : 0 ≤ c) (c1 : c < 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) (b0 : 0 ≤ k₂) (b1 : k₂ ≤ 1)
    (e1 : |k₁ - k| ≤ η) (e2 : |k₂ - k ^ 2| ≤ η) :
    (1 + c * k) * (2 * (1 + k) - h ^ 2) ^ 2 - 32 * η ≤ c * h ^ 4 * k₁ - 4 * c * h ^ 2 * k₁ - 4 * c * h ^ 2 * k₂ +
        4 * c * k₁ * k₂ + 4 * c * k₁ +
      8 * c * k₂ + h ^ 4 - 4 * h ^ 2 * k₁ - 4 * h ^ 2 + 8 * k₁ + 4 * k₂ + 4 := by
  obtain ⟨u, hu⟩ : ∃ u, u = h ^ 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u4 : h ^ 4 = u * u := by rw [hu]; ring
  rw [u4, ← hu]
  rw [← hu] at h2
  have cu : 0 ≤ c * u := mul_nonneg c0 u0
  have cu1 : c * u ≤ c := mul_le_of_le_one_right c0 h2
  have cuu : 0 ≤ c * u * u := mul_nonneg cu u0
  have cuu1 : c * u * u ≤ c * u := mul_le_of_le_one_right cu h2
  have ck : 0 ≤ c * k := mul_nonneg c0 k0
  have ck1 : c * k ≤ c := mul_le_of_le_one_right c0 k1
  have cb : 0 ≤ c * k₂ := mul_nonneg c0 b0
  have cb1 : c * k₂ ≤ c := mul_le_of_le_one_right c0 b1
  obtain ⟨g, hg⟩ : ∃ g, g = c * u * u - 4 * (c * u) + 4 * (c * k₂) + 4 * c - 4 * u + 8 := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = 4 * (c * k) + 8 * c + 4 - 4 * (c * u) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; linarith
  have g1 : g ≤ 16 := by rw [hg]; linarith
  have g2 : 0 ≤ g' := by rw [hg']; linarith
  have g3 : g' ≤ 16 := by rw [hg']; linarith
  have bd : ∀ {x t : ℝ}, |x| ≤ η → 0 ≤ t → t ≤ 16 → -(16 * η) ≤ x * t := fun {x t} hx t0 t1 => by
    have a : |x * t| ≤ η * 16 := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul hx t1 t0 ((abs_nonneg _).trans hx)
    linarith [(abs_le.mp a).1]
  have r1 := bd e1 g0 g1
  have r2 := bd e2 g2 g3
  have e : c * (u * u) * k₁ - 4 * c * u * k₁ - 4 * c * u * k₂ + 4 * c * k₁ * k₂ + 4 * c * k₁ + 8 * c * k₂ + u * u - 4 * u * k₁ -
      4 * u + 8 * k₁ +
      4 * k₂ + 4 = (1 + c * k) * (2 * (1 + k) - u) ^ 2 + (k₁ - k) * g + (k₂ - k ^ 2) * g' := by rw [hg, hg']; ring
  rw [e]; linarith

/-- **An explicit bound for errors that are rare and large.** `k₁` and `k₂` are the moments of the factor, `k` is its value
without errors, and `η` is the chance of a batch with an error. -/
theorem lower {k₁ k₂ η : ℝ} (h2 : h ^ 2 ≤ 1) (c0 : 0 ≤ c) (c1 : c < 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) (a0 : 0 ≤ k₁) (a1 : k₁ ≤ 1)
    (b0 : 0 ≤ k₂)
    (b1 : k₂ ≤ k₁) (e1 : |k₁ - k| ≤ η) (e2 : |k₂ - k ^ 2| ≤ η) (hη : 16 * η ≤ 1 - c) :
    (1 + 8 * η / (1 - c)) * va h c k (k ^ 2) 0 ≤ va h c k₁ k₂ (128 * η) := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans e1
  have kk : k ^ 2 ≤ k := by nlinarith
  have D := den_ge h2 c0 c1 a0 a1 b1
  have D0 := den_ge h2 c0 c1 k0 k1 kk
  have D1 := den_le h2 c0 c1 e1 e2
  have num := num_ge h2 c0 c1 k0 k1 b0 (b1.trans a1) e1 e2
  have d1 : 0 < dn h c k₁ k₂ := by linarith
  have d0 : 0 < dn h c k (k ^ 2) := by linarith
  have u0 := sq_nonneg h
  obtain ⟨P₀, hP⟩ : ∃ P, P = (1 + c * k) * (2 * (1 + k) - h ^ 2) ^ 2 := ⟨_, rfl⟩
  rw [← hP] at num
  have ck : 0 ≤ c * k := mul_nonneg c0 k0
  have ck1 : c * k ≤ 1 := mul_le_one₀ c1.le k0 k1
  have P0 : 0 ≤ P₀ := by rw [hP]; positivity
  have P1 : P₀ ≤ 32 := by
    have n1 : (2 * (1 + k) - h ^ 2) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc P₀ ≤ 2 * 4 ^ 2 := by rw [hP]; exact mul_le_mul (by linarith) n1 (sq_nonneg _) (by norm_num)
      _ = 32 := by norm_num
  have V0 : va h c k (k ^ 2) 0 = (1 - c) / 4 * P₀ / dn h c k (k ^ 2) := by rw [noise_free, hP]; ring
  have V1 : (128 * η + (1 - c) / 4 * (P₀ - 32 * η)) / dn h c k₁ k₂ ≤ va h c k₁ k₂ (128 * η) := by
    unfold va
    refine div_le_div_of_nonneg_right (add_le_add ?_ (mul_le_mul_of_nonneg_left num (by linarith))) d1.le
    have : 1 ≤ (1 + c) * (1 + c * k₁) - c * h ^ 2 := by
      have t1 : c * h ^ 2 ≤ c := mul_le_of_le_one_right c0 h2
      have t2 : 0 ≤ (1 + c) * (c * k₁) := by positivity
      linarith [(by ring : (1 + c) * (1 + c * k₁) = 1 + c + (1 + c) * (c * k₁))]
    exact le_mul_of_one_le_right (by linarith) this
  refine le_trans ?_ V1
  rw [V0, le_div_iff₀ d1]
  obtain ⟨d, hd⟩ : ∃ d, d = dn h c k (k ^ 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - c := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; linarith
  have y1 : y ≤ 1 := by rw [hy]; linarith
  rw [← hd] at D0 D1 d0 ⊢
  rw [← hy] at D0 hη ⊢
  clear V0 V1 num D hP hd hy
  have f1 : (1 + 8 * η / y) * (y / 4 * P₀ / d) * dn h c k₁ k₂ ≤ (1 + 8 * η / y) * (y / 4 * P₀ / d) * (d + 6 * η) :=
    mul_le_mul_of_nonneg_left D1 (by positivity)
  refine f1.trans ?_
  have f2 : (1 + 8 * η / y) * (y / 4 * P₀ / d) * (d + 6 * η) = (y + 8 * η) / 4 * P₀ * (d + 6 * η) / d := by field_simp
  rw [f2, div_le_iff₀ d0]
  have f3 : P₀ * ((y + 8 * η) * η) ≤ 32 * ((y + 8 * η) * η) := mul_le_mul_of_nonneg_right P1 (by positivity)
  have f4 : P₀ * (d * η) ≤ 32 * (d * η) := mul_le_mul_of_nonneg_right P1 (by positivity)
  have f6 : η * (16 * η) ≤ η * y := mul_le_mul_of_nonneg_left hη η0
  have f7 : η * (2 * y) ≤ η * d := mul_le_mul_of_nonneg_left D0 η0
  have f8 : y * (d * η) ≤ 1 * (d * η) := mul_le_mul_of_nonneg_right y1 (by positivity)
  have f9 : 0 ≤ d * η := by positivity
  have l1 : (y + 8 * η) / 4 * P₀ * (d + 6 * η) = y / 4 * P₀ * d + 2 * (P₀ * (d * η)) + 3 / 2 * (P₀ * ((y + 8 * η) * η)) := by ring
  have l2 : (128 * η + y / 4 * (P₀ - 32 * η)) * d = y / 4 * P₀ * d + 128 * (d * η) - 8 * (y * (d * η)) := by ring
  rw [l1, l2]
  linarith [(by ring : (y + 8 * η) * η = η * y + 1 / 2 * (η * (16 * η))), (by ring : η * (2 * y) = 2 * (η * y)),
      (by ring : η * d = d * η)]

/-- The bound of `rate` before the powers are collected. -/
theorem rate_gen [Nonempty J] (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {δ Mδ γ m : ℝ} (δ0 : 0 ≤ δ) (hM : 0 < Mδ)
    (hγ : 0 < γ)
    (h0 : 0 < h) (h2 : h ^ 2 ≤ 1)
    (small : 16 * (Mδ * Fintype.card J * (h ^ 2 / (128 * Fintype.card J ^ 2)) ^ (1 + δ)) ≤ 1 - exp (-γ * h)) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧ ∑ i, w i * (ξ i ^ 2) ^ (1 + δ) = Mδ ∧
      ∃ V₀ V : ℝ, 0 < V₀ ∧ (1 + 8 * (Mδ * Fintype.card J * (h ^ 2 / (128 * Fintype.card J ^ 2)) ^ (1 + δ)) / (γ * h)) * V₀ ≤ V ∧
        (∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w 0 m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k)
            atTop (𝓝 V₀)) ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w ξ m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k)
            atTop (𝓝 V) := by
  have B1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  rw [← hN] at B1 small ⊢
  have N0 : 0 < N := by linarith
  have gh : 0 < γ * h := mul_pos hγ h0
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact (exp_pos _).le
  have c1 : c < 1 := by rw [hc]; exact exp_lt_one_iff.mpr (by linarith)
  have c2 : exp (-2 * γ * h) = c ^ 2 := by rw [hc, ← exp_nat_mul]; congr 1; push_cast; ring
  have c3 : 0 < 1 - c ^ 2 := by nlinarith
  have cs1 : c ^ 2 + √(1 - c ^ 2) ^ 2 = 1 := by rw [sq_sqrt c3.le]; ring
  have s0 : 0 < √(1 - c ^ 2) := sqrt_pos.mpr c3
  have c4 : 1 - c ≤ γ * h := by have := add_one_le_exp (-γ * h); rw [← hc] at this; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = Mδ * (h ^ 2 / (128 * N ^ 2)) ^ (1 + δ) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have pe : Mδ * N * (h ^ 2 / (128 * N ^ 2)) ^ (1 + δ) = N * p := by rw [hp]; ring
  rw [← hc, pe] at small
  rw [← hc, c2, pe]
  have p1 : p ≤ 1 := by nlinarith
  obtain ⟨M, hM'⟩ : ∃ M, M = √(128 * N ^ 2 / h ^ 2) := ⟨_, rfl⟩
  have M2 : M ^ 2 = 128 * N ^ 2 / h ^ 2 := by rw [hM']; exact sq_sqrt (by positivity)
  have w0 := wt_nonneg p0.le p1
  have m0 : ∑ i, wt p i * sc M i = 0 := by simp [wt, sc, Fin.sum_univ_three]
  have v0 : h ^ 2 / Fintype.card J * ∑ i, wt p i * sc M i ^ 2 = 128 * (N * p) := by
    have : ∑ i, wt p i * sc M i ^ 2 = p * M ^ 2 := by simp [wt, sc, Fin.sum_univ_three]; ring
    rw [this, M2, ← hN]; field_simp
  have mo : ∑ i, wt p i * (sc M i ^ 2) ^ (1 + δ) = Mδ := by
    have : ∑ i, wt p i * (sc M i ^ 2) ^ (1 + δ) = p * (M ^ 2) ^ (1 + δ) := by
      simp [wt, sc, Fin.sum_univ_three, zero_rpow (by linarith : (1 : ℝ) + δ ≠ 0)]; ring
    rw [this, hp, M2, mul_assoc, ← mul_rpow (by positivity) (by positivity)]
    have : h ^ 2 / (128 * N ^ 2) * (128 * N ^ 2 / h ^ 2) = 1 := by field_simp
    rw [this, one_rpow, mul_one]
  have n1 := near (J := J) (M := M) f f0 f1 p0.le p1
  have n2 := near (J := J) (M := M) (fun g => f g ^ 2) (fun g => sq_nonneg _) (fun g => pow_le_one₀ (f0 g) (f1 g)) p0.le p1
  rw [← hN] at n1 n2
  have pn := pr_nonneg (J := J) w0
  have ps := pr_sum (J := J) (wt_sum p)
  have low := lower h2 c0 c1 (f0 0) (f1 0) (sum_nonneg fun β _ => mul_nonneg (pn β) (f0 _))
    ((sum_le_sum fun β (_ : β ∈ univ) => mul_le_of_le_one_right (pn β) (f1 fun j => sc M (β j))).trans ps.le)
    (sum_nonneg fun β _ => mul_nonneg (pn β) (sq_nonneg _)) (sum_le_sum fun β _ => mul_le_mul_of_nonneg_left
      (by nlinarith [f0 fun j => sc M (β j), f1 fun j => sc M (β j)]) (pn β)) n1 n2 small
  have V0 := noise_free_pos (by linarith : h ^ 2 < 2) c0 c1 (f0 0) (f1 0)
  refine ⟨wt p, sc M, w0, wt_sum p, m0, mo, _, _, V0, le_trans (mul_le_mul_of_nonneg_right ?_ V0.le) low,
    fun X hX => silent f f0 f1 w0 (wt_sum p) h0 (by linarith) c0 cs1 s0 hX,
    fun X hX => noisy f f0 f1 w0 (wt_sum p) m0 v0 h0 (by linarith) c0 cs1 s0 hX⟩
  have : 8 * (N * p) / (γ * h) ≤ 8 * (N * p) / (1 - c) := div_le_div_of_nonneg_left (by positivity) (by linarith) c4
  linarith

/-- **The order of the loss is the best possible.** For every rule `f` with values in `[0, 1]` there are scores with the moment `E
|ξ|^(2 + 2 δ) = Mδ` for which the stationary variance `V` is too large by at least a term of order `h^(1 + 2 δ)`, compared with
the variance `V₀` that the same rule has without noise. The batch size is `card J`. -/
theorem rate [Nonempty J] (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {δ Mδ γ m : ℝ} (δ0 : 0 ≤ δ) (hM : 0 < Mδ)
    (hγ : 0 < γ)
    (h0 : 0 < h) (h1 : h ≤ 1) (g1 : γ * h ≤ 1) (small : Mδ * h ≤ 4 * γ * Fintype.card J) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧ ∑ i, w i * (ξ i ^ 2) ^ (1 + δ) = Mδ ∧
      ∃ V₀ V : ℝ, 0 < V₀ ∧ (1 + 8 / 128 ^ (1 + δ) * (Mδ * h ^ (1 + 2 * δ) / (γ * (Fintype.card J : ℝ) ^ (1 + 2 * δ)))) * V₀ ≤ V ∧
        (∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w 0 m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k)
            atTop (𝓝 V₀)) ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w ξ m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k)
            atTop (𝓝 V) := by
  have B1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have key : 8 / 128 ^ (1 + δ) * (Mδ * h ^ (1 + 2 * δ) / (γ * N ^ (1 + 2 * δ))) =
      8 * (Mδ * N * (h ^ 2 / (128 * N ^ 2)) ^ (1 + δ)) / (γ * h) := by
    rw [← hN] at B1
    have N0 : 0 < N := by linarith
    have p : ∀ {x : ℝ}, 0 < x → (x ^ 2) ^ (1 + δ) = x ^ (1 + 2 * δ) * x := fun {x} x0 => by
      rw [← rpow_natCast x 2, ← rpow_mul x0.le, ← rpow_add_one x0.ne']; congr 1; push_cast; ring
    have q1 : 0 < N ^ (1 + 2 * δ) := rpow_pos_of_pos N0 _
    have q2 : (0 : ℝ) < 128 ^ (1 + δ) := rpow_pos_of_pos (by norm_num) _
    rw [div_rpow (by positivity) (by positivity), mul_rpow (by norm_num) (by positivity), p h0, p N0]
    field_simp
  rw [hN] at key
  rw [key]
  refine rate_gen f f0 f1 δ0 hM hγ h0 (by nlinarith) ?_
  rw [← hN] at B1 small ⊢
  have N0 : 0 < N := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = h ^ 2 / (128 * N ^ 2) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; nlinarith
  have a2 : a ^ (1 + δ) ≤ a := by
    calc a ^ (1 + δ) ≤ a ^ (1 : ℝ) := rpow_le_rpow_of_exponent_ge a0 a1 (by linarith)
      _ = a := rpow_one a
  have gh : 0 < γ * h := mul_pos hγ h0
  have e1 : γ * h / 2 ≤ 1 - exp (-γ * h) := by
    have x1 := add_one_le_exp (γ * h)
    have x2 : exp (-γ * h) * exp (γ * h) = 1 := by rw [← exp_add]; simp
    have x3 := exp_pos (-γ * h)
    have x4 : exp (-γ * h) * (γ * h + 1) ≤ 1 := (mul_le_mul_of_nonneg_left x1 x3.le).trans x2.le
    nlinarith
  rw [← ha]
  refine le_trans ?_ e1
  calc 16 * (Mδ * N * a ^ (1 + δ)) ≤ 16 * (Mδ * N * a) := by gcongr
    _ = Mδ * h * h / (8 * N) := by rw [ha]; field_simp; ring
    _ ≤ 4 * γ * N * h / (8 * N) := by gcongr
    _ = γ * h / 2 := by field_simp; ring

/-- **The consequence for accuracy.** The target has the variance one. If noise raises the variance of a rule from `V₀` to at
least `(1 + e) V₀`, then one of the two is wrong by at least `e / (2 + e)`. -/
theorem both {V₀ V e : ℝ} (e0 : 0 ≤ e) (hV : (1 + e) * V₀ ≤ V) : e / (2 + e) ≤ max |V₀ - 1| |V - 1| := by
  rw [div_le_iff₀ (by linarith)]
  obtain ⟨a, ha⟩ : ∃ a, a = max |V₀ - 1| |V - 1| := ⟨_, rfl⟩
  have a1 : 1 - a ≤ V₀ := by have := (neg_abs_le (V₀ - 1)); have := le_max_left |V₀ - 1| |V - 1|; rw [← ha] at this; linarith
  have a2 : V ≤ 1 + a := by have := (le_abs_self (V - 1)); have := le_max_right |V₀ - 1| |V - 1|; rw [← ha] at this; linarith
  rw [← ha]
  nlinarith

end rule

/-! ### The power of the batch size -/

section jump

open BatchVar

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ}

/-- The variance of a sum of independent draws is at most the sum of the second moments. -/
theorem sum_var (w1 : ∑ i, w i = 1) (T : ι → ℝ) :
    Ex w (fun β : J → ι => (∑ j, T (β j) - Fintype.card J * ∑ x, w x * T x) ^ 2) ≤ Fintype.card J * ∑ x, w x * T x ^ 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∑ x, w x * T x := ⟨_, rfl⟩
  rw [← hμ]
  have a : ∀ β : J → ι, (∑ j, T (β j) - Fintype.card J * μ) ^ 2 = ∑ i, ∑ j, (T (β i) - μ) * (T (β j) - μ) := fun β => by
    have : ∑ j, T (β j) - Fintype.card J * μ = ∑ j, (T (β j) - μ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [this, sq, sum_mul_sum]
  simp only [a, Ex_sum]
  have z : ∑ x, w x * (T x - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, w1, one_mul, ← hμ, sub_self]
  have o : ∀ i j : J, Ex w (fun β : J → ι => (T (β i) - μ) * (T (β j) - μ)) =
      if i = j then ∑ x, w x * (T x - μ) ^ 2 else 0 := fun i j => by
    split_ifs with k
    · subst k
      rw [← Ex_single w1 i fun x => (T x - μ) ^ 2]
      congr 1; funext β; ring
    · rw [Ex_pair w1 k fun x y => (T x - μ) * (T y - μ)]
      have : ∀ x, ∑ y, w y * ((T x - μ) * (T y - μ)) = (T x - μ) * ∑ y, w y * (T y - μ) := fun x => by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      simp only [this, z, mul_zero, sum_const_zero]
  simp only [o, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have v : ∑ x, w x * (T x - μ) ^ 2 = ∑ x, w x * T x ^ 2 - μ ^ 2 := by
    have : ∀ x, w x * (T x - μ) ^ 2 = w x * T x ^ 2 - 2 * μ * (w x * T x) + μ ^ 2 * w x := fun x => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [w1, ← hμ]; ring
  rw [v]; linarith [sq_nonneg μ]

/-- **One large term.** The excess of a sum of independent nonnegative terms over `ω` is at most the sum of their moments of order
`1 + δ`, divided by `ω^δ`, when the mean of the sum is at most `ω / 2`. -/
theorem jump (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) {Y : ι → ℝ} (Y0 : ∀ i, 0 ≤ Y i) {ω δ : ℝ} (ω0 : 0 < ω) (δ0 : 0 ≤ δ)
    (δ1 : δ ≤ 1) (half : Fintype.card J * ∑ x, w x * Y x ≤ ω / 2) :
    Ex w (fun β : J → ι => ∑ j, Y (β j) - min (∑ j, Y (β j)) ω) ≤ Fintype.card J * ((∑ x, w x * Y x ^ (1 + δ)) / ω ^ δ) := by
  have p : 0 < ω ^ δ := rpow_pos_of_pos ω0 δ
  obtain ⟨T, hT⟩ : ∃ T : ι → ℝ, T = fun x => if Y x ≤ ω then Y x else 0 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ι → ℝ, R = fun x => if Y x ≤ ω then 0 else Y x := ⟨_, rfl⟩
  have TR : ∀ x, Y x = T x + R x := fun x => by rw [hT, hR]; dsimp only; split_ifs <;> ring
  have R0 : ∀ x, 0 ≤ R x := fun x => by rw [hR]; dsimp only; split_ifs; exacts [le_rfl, Y0 x]
  have TY : ∀ x, T x ≤ Y x := fun x => by linarith [TR x, R0 x]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Fintype.card J * ∑ x, w x * T x := ⟨_, rfl⟩
  have μ1 : μ ≤ ω / 2 := by
    rw [hμ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) half
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (TY x) (w0 x)
  have key : ∀ β : J → ι, ∑ j, Y (β j) - min (∑ j, Y (β j)) ω ≤
      1 / (2 * ω) * (∑ j, T (β j) - μ) ^ 2 + ∑ j, R (β j) := fun β => by
    have e : ∑ j, Y (β j) = ∑ j, T (β j) + ∑ j, R (β j) := by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => TR _
    have r0 : 0 ≤ ∑ j, R (β j) := sum_nonneg fun j _ => R0 _
    rw [e]
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ j, T (β j) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = ∑ j, R (β j) := ⟨_, rfl⟩
    rw [← hs, ← hr]; rw [← hr] at r0
    have q0 : 0 ≤ 1 / (2 * ω) * (s - μ) ^ 2 := by positivity
    have q : s - ω ≤ 1 / (2 * ω) * (s - μ) ^ 2 := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      rcases le_total s ω with k | k
      · nlinarith [sq_nonneg (s - μ)]
      · have a : (s - ω) * (2 * ω) ≤ (s - ω) * (4 * (ω - μ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith [sq_nonneg (s - ω - (ω - μ))]
    rcases le_total (s + r) ω with k | k
    · rw [min_eq_left k]; linarith
    · rw [min_eq_right k]; linarith
  have loc : ∀ x, 1 / (2 * ω) * T x ^ 2 + R x ≤ Y x ^ (1 + δ) / ω ^ δ := fun x => by
    obtain ⟨y, hy⟩ : ∃ y, y = Y x := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by rw [hy]; exact Y0 x
    have pw : y ^ (1 + δ) = y * y ^ δ := by rw [rpow_add_of_nonneg y0 zero_le_one δ0, rpow_one]
    rw [hT, hR]; dsimp only
    rw [← hy, pw, le_div_iff₀ p]
    split_ifs with k
    · have a : y * ω ^ δ ≤ ω * y ^ δ := by
        have b : y ^ (1 - δ) ≤ ω ^ (1 - δ) := rpow_le_rpow y0 k (by linarith)
        have c : y = y ^ (1 - δ) * y ^ δ := by
          rw [← rpow_add_of_nonneg y0 (by linarith) δ0, sub_add_cancel, rpow_one]
        have d : ω = ω ^ (1 - δ) * ω ^ δ := by rw [← rpow_add ω0, sub_add_cancel, rpow_one]
        calc y * ω ^ δ = y ^ (1 - δ) * (y ^ δ * ω ^ δ) := by rw [← mul_assoc, ← c]
          _ ≤ ω ^ (1 - δ) * (y ^ δ * ω ^ δ) := mul_le_mul_of_nonneg_right b (by positivity)
          _ = ω ^ (1 - δ) * ω ^ δ * y ^ δ := by ring
          _ = ω * y ^ δ := by rw [← d]
      have b := mul_le_mul_of_nonneg_left a y0
      have c : 0 ≤ y * (ω * y ^ δ) := by positivity
      have e : (1 / (2 * ω) * y ^ 2 + 0) * ω ^ δ = 1 / (2 * ω) * (y * (y * ω ^ δ)) := by ring
      rw [e]
      calc _ ≤ 1 / (2 * ω) * (y * (ω * y ^ δ)) := mul_le_mul_of_nonneg_left b (by positivity)
        _ = 1 / 2 * (y * y ^ δ) := by field_simp
        _ ≤ y * y ^ δ := by linarith [mul_nonneg y0 (rpow_nonneg y0 δ)]
    · have a : ω ^ δ ≤ y ^ δ := rpow_le_rpow ω0.le (not_le.mp k).le δ0
      have := mul_le_mul_of_nonneg_left a y0
      calc _ = y * ω ^ δ := by ring
        _ ≤ _ := this
  have E := Ex_mono (w := w) w0 key
  rw [Ex_add, Ex_mul, Ex_sum] at E
  have V := sum_var (J := J) w1 T
  rw [← hμ] at V
  simp only [fun j : J => Ex_single w1 j R, sum_const, card_univ, nsmul_eq_mul] at E
  have V' := mul_le_mul_of_nonneg_left V (by positivity : 0 ≤ 1 / (2 * ω))
  refine E.trans ((add_le_add V' le_rfl).trans ?_)
  have f : 1 / (2 * ω) * (Fintype.card J * ∑ x, w x * T x ^ 2) + Fintype.card J * ∑ x, w x * R x =
      Fintype.card J * ∑ x, w x * (1 / (2 * ω) * T x ^ 2 + R x) := by
    have : ∀ x, w x * (1 / (2 * ω) * T x ^ 2 + R x) = 1 / (2 * ω) * (w x * T x ^ 2) + w x * R x := fun x => by ring
    simp only [this, sum_add_distrib, ← mul_sum]; ring
  rw [f]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sum_div]
  refine sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (loc x) (w0 x)).trans (le_of_eq ?_)
  ring

end jump

section paper

open AlgoTwo CutSharp BatchVar CutRule NoiseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {ω h δ : ℝ}

/-- The printed excess is at most the excess of the bound `La`. -/
theorem exc_La (hN : 2 ≤ Fintype.card J) (β : J → ι) : exc ω (Rb ξ h β) ≤ La ξ h β - min (La ξ h β) ω := by
  refine Real.iSup_le (fun i => ?_) (sub_nonneg.mpr (min_le_left _ _))
  have sR : ∀ x y, ⟪Rb ξ h β x, y⟫ = ⟪x, Rb ξ h β y⟫ := fun x y => by
    change ⟪(1 / 2 : ℝ) • Zh ξ h β x, y⟫ = ⟪x, (1 / 2 : ℝ) • Zh ξ h β y⟫
    rw [real_inner_smul_left, real_inner_smul_right, Zh_sym]
  have a : ev (Rb ξ h β) i ≤ La ξ h β := by
    have := top_le (ξ := ξ) (h := h) hN β (eb (Rb ξ h β) i)
    rwa [← ev_form sR, (eb (Rb ξ h β)).orthonormal.1 i, one_pow, mul_one] at this
  rcases le_total (ev (Rb ξ h β) i) ω with k | k
  · rw [min_eq_left k, sub_self]; exact sub_nonneg.mpr (min_le_left _ _)
  · rw [min_eq_right k, min_eq_right (k.trans a)]; linarith

/-- **The mean excess of the largest eigenvalue**, from moments of order `2 + 2 δ` of the scores, for every `δ ≥ 0`. -/
theorem exc_tail (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (ω0 : 0 < ω) (δ0 : 0 ≤ δ) :
    ∑ β : J → ι, pr w β * exc ω (Rb ξ h β) ≤
      cd δ / ω ^ δ * (h ^ 2 / (2 * (Fintype.card J - 1))) ^ (1 + δ) * ∑ x, w x * (‖ξ x‖ ^ 2) ^ (1 + δ) := by
  have p : 0 ≤ cd δ / ω ^ δ := div_nonneg (cd_nonneg δ0) (rpow_nonneg ω0.le _)
  refine (sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (exc_La hN β) (pr_nonneg w0 β)).trans ?_
  refine (excess_tail (pr_nonneg w0) ω0 δ0 fun β => La_nonneg (ξ := ξ) (h := h) hN β).trans ?_
  calc _ = cd δ / ω ^ δ * ∑ β : J → ι, pr w β * La ξ h β ^ (1 + δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (La_moment (J := J) (ξ := ξ) (h := h) w0 w1 hN δ0) p
    _ = _ := by ring

/-- The excess of the bound `La` when the total noise is small. -/
theorem La_jump (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (ω0 : 0 < ω) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (ht : h ^ 2 / (2 * (Fintype.card J - 1)) * tr w ξ ≤ ω / 2) :
    ∑ β : J → ι, pr w β * (La ξ h β - min (La ξ h β) ω) ≤ Fintype.card J / ω ^ δ *
      (h ^ 2 / (2 * Fintype.card J * (Fintype.card J - 1))) ^ (1 + δ) * ∑ x, w x * (‖ξ x‖ ^ 2) ^ (1 + δ) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : 0 < (Fintype.card J : ℝ) := by linarith
  have n1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = h ^ 2 / (2 * Fintype.card J * (Fintype.card J - 1) : ℝ) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have e : ∀ β : J → ι, La ξ h β = ∑ j, a * ‖ξ (β j)‖ ^ 2 := fun β => by
    unfold La; rw [← mul_sum, ← mul_sum, ha]; field_simp
  have k := jump (J := J) (Y := fun x => a * ‖ξ x‖ ^ 2) w0 w1 (fun x => by positivity) ω0 δ0 δ1 (by
    refine le_trans (le_of_eq ?_) ht
    have : ∀ x, w x * (a * ‖ξ x‖ ^ 2) = a * (w x * ‖ξ x‖ ^ 2) := fun x => by ring
    simp only [this, ← mul_sum]
    rw [tr, ha]; field_simp)
  simp only [e]
  refine k.trans (le_of_eq ?_)
  have : ∀ x, w x * (a * ‖ξ x‖ ^ 2) ^ (1 + δ) = a ^ (1 + δ) * (w x * (‖ξ x‖ ^ 2) ^ (1 + δ)) := fun x => by
    rw [mul_rpow a0 (by positivity)]; ring
  simp only [this, ← mul_sum]
  rw [← ha]; ring

/-- **The mean excess with the best power of the batch size**, for `0 ≤ δ ≤ 1` and a small total noise. -/
theorem exc_sharp (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (ω0 : 0 < ω) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (ht : h ^ 2 / (2 * (Fintype.card J - 1)) * tr w ξ ≤ ω / 2) :
    ∑ β : J → ι, pr w β * exc ω (Rb ξ h β) ≤ Fintype.card J / ω ^ δ *
      (h ^ 2 / (2 * Fintype.card J * (Fintype.card J - 1))) ^ (1 + δ) * ∑ x, w x * (‖ξ x‖ ^ 2) ^ (1 + δ) :=
  (sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (exc_La hN β) (pr_nonneg w0 β)).trans (La_jump w0 w1 hN ω0 δ0 δ1 ht)

variable [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E} {m : E}

/-- **Every bound for the mean excess gives a bound for the variances.** -/
theorem heavy_gen (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) {γ L : ℝ}
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    (hL : ∑ β : J → ι, pr w β * exc (3 / 2) (Rb ξ h β) ≤ L) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ max 1.146 (1 + 0.354 * L * (1 + 2 / (γ * h))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  obtain ⟨I, h1, Γ, h2, h3⟩ := algo2_limit (m := m) w0 w1 hξ hN sH posH h0 hγ hH hz (l := fun β => exc (3 / 2) (Rb ξ h β))
    (fun β => exc_nonneg _) fun β => exc_top (T.sym β)
  refine ⟨I, h1, Γ, fun y => ⟨(h2 y).1, (h2 y).2.trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH h1 y))⟩, h3⟩
  have gh : 0 < γ * h := mul_pos hγ h0
  have e1 : exp (-(γ * h)) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [show -γ * h = -(γ * h) by ring]
  have s0 : 0 ≤ ∑ β : J → ι, pr w β * exc (3 / 2) (Rb ξ h β) := sum_nonneg fun β _ => mul_nonneg (pr_nonneg w0 β) (exc_nonneg _)
  have t0 : 0 ≤ (1 + exp (-(γ * h))) / (1 - exp (-(γ * h))) := div_nonneg (by positivity) (by linarith)
  have f := mul_le_mul hL (coth_le gh) t0 (s0.trans hL)
  exact max_le_max le_rfl (by linarith)

/-- **Bounds with the best power of the batch size.** The total noise is small and `0 ≤ δ ≤ 1`. The noise that the cut misses adds
at most a term of order `Mδ h^(1 + 2 δ) / (γ B^(1 + 2 δ))`, which is the order of the loss in `rate`. -/
theorem heavy_sharp (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) {γ : ℝ}
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    (ht : h ^ 2 / (2 * (Fintype.card J - 1)) * tr w ξ ≤ 3 / 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤
        max 1.146 (1 + 0.354 * (Fintype.card J / (3 / 2) ^ δ * (h ^ 2 / (2 * Fintype.card J * (Fintype.card J - 1))) ^ (1 + δ) *
          ∑ x, w x * (‖ξ x‖ ^ 2) ^ (1 + δ)) * (1 + 2 / (γ * h))) * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ :=
  heavy_gen w0 w1 hξ hN sH posH h0 hγ hH hz (exc_sharp w0 w1 hN (by norm_num) δ0 δ1 (by linarith))

/-- **The relative form.** If the moments of order `1 + δ` of the half estimates are controlled by the noise in every direction,
the bounds do not depend on the refresh. -/
theorem heavy_rel (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (δ0 : 0 ≤ δ)
    {γ σ : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2)
    (σ0 : 0 ≤ σ) (mom : ∀ e, ∑ β : J → ι, pr w β * ⟪diag (eb (Rb ξ h β)) (fun i => ev (Rb ξ h β) i ^ (1 + δ)) e, e⟫ ≤
      σ * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫) (hs : cd δ * σ < (3 / 2) ^ δ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 0.841 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ 1.146 * (1 - cd δ * σ / (3 / 2) ^ δ)⁻¹ * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂law2 J w ξ (3 / 2) H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have p : (0 : ℝ) < (3 / 2) ^ δ := rpow_pos_of_pos (by norm_num) δ
  have c0 : 0 ≤ cd δ * σ / (3 / 2) ^ δ := div_nonneg (mul_nonneg (cd_nonneg δ0) σ0) p.le
  have c1 : cd δ * σ / (3 / 2) ^ δ < 1 := (div_lt_one p).mpr hs
  exact half_rel T sH posH h0 hγ hH (fun e => by rw [half_cov w0 w1 hξ hN]; exact hz e)
    ((one_le_inv₀ (by linarith)).mpr (by linarith)) (share_tail T (by norm_num) δ0 mom hs)

end paper

/-! ### The formula of the paper and an example -/

section numbers

open BatchVar NoiseLimit

/-- The stationary variance in the form of the paper. -/
theorem va_form (h c k₁ k₂ Z : ℝ) : va h c k₁ k₂ Z =
    (4 * Z * ((1 + c) * (1 + c * k₁) - c * h ^ 2) + (1 - c) * ((1 + c * k₁) * (2 * (1 + k₁) - h ^ 2) ^ 2 +
      4 * (k₂ - k₁ ^ 2) * (1 + 2 * c + c * k₁ - c * h ^ 2))) / (4 * dn h c k₁ k₂) := by
  unfold va
  rw [mul_comm (4 : ℝ) (dn h c k₁ k₂), ← div_div, div_right_comm]
  congr 1; ring

/-- The variance with exact gradients and without damping. -/
theorem exact_gradient {h c : ℝ} (h2 : h ^ 2 < 2) (c0 : 0 ≤ c) (c1 : c < 1) : va h c 1 (1 ^ 2) 0 = 1 - h ^ 2 / 4 := by
  have d := dn_pos h2 c0 c1 zero_le_one le_rfl (by norm_num : (1 : ℝ) ^ 2 ≤ 1)
  rw [noise_free, div_eq_iff d.ne']; unfold dn; ring

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **A loss of a quarter that no rule avoids.** The kick noise has the variance `0.4`, the largest value that the step rule
allows, and `γ h ≤ 0.28`. For every rule `f` there are scores for which the variance with noise or the variance without noise is
wrong by at least a quarter of the true value, and one percent bounds the chance that `K₀` batches reveal the noise. -/
theorem quarter [Nonempty J] (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {h γ m : ℝ} (h0 : 0 < h) (h2 : h ^ 2 < 2)
    (hγ : 0 < γ) (small : γ * h ≤ 0.28) (K₀ : ℕ) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧ h ^ 2 / Fintype.card J * ∑ i, w i * ξ i ^ 2 = 0.4 ∧
      K₀ * loud J w ξ ≤ 1 / 100 ∧ ∃ V₀ V : ℝ, 1 / 4 ≤ max |V₀ - 1| |V - 1| ∧
        (∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w 0 m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k)
            atTop (𝓝 V₀)) ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w ξ m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k)
            atTop (𝓝 V) := by
  have gh : 0 < γ * h := mul_pos hγ h0
  have c1 : exp (-(γ * h)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have c2 : exp (-2 * γ * h) = exp (-(γ * h)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have c0 := exp_pos (-(γ * h))
  have c3 : 0 < 1 - exp (-(γ * h)) ^ 2 := by nlinarith
  rw [show -γ * h = -(γ * h) by ring, c2]
  obtain ⟨w, ξ, w0, w1, a, b, l, V₀, V, V0, low, t1, t2⟩ := no_rule (J := J) f f0 f1 (m := m) (Z := 0.4) (ε := 1 / 100)
    h0 h2 c0.le (by rw [sq_sqrt c3.le]; ring) (sqrt_pos.mpr c3) (by norm_num) (by norm_num) K₀
  refine ⟨w, ξ, w0, w1, a, b, l, V₀, V, ?_, t1, t2⟩
  have k := le_coth gh
  have k2 : 7.14 ≤ 2 / (γ * h) := by rw [le_div_iff₀ gh]; linarith
  have k3 : (1 + 0.7) * V₀ ≤ V := (mul_le_mul_of_nonneg_right (by linarith) V0.le).trans low
  have := both (by norm_num) k3
  norm_num at this ⊢
  rcases this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The damping from two halves in one dimension is a number in `[0, 1]`, so `no_rule` covers the algorithm. `x` and `y` are the
two estimates after the cut. -/
theorem algo_factor {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 3 / 2) (y0 : 0 ≤ y) (y1 : y ≤ 3 / 2) :
    0 ≤ 1 - (x + y) / 4 - (x - y) ^ 2 / 32 ∧ 1 - (x + y) / 4 - (x - y) ^ 2 / 32 ≤ 1 := by
  constructor <;> nlinarith [mul_nonneg x0 y0, mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1), sq_nonneg (x - y),
    mul_nonneg x0 (sub_nonneg.mpr x1), mul_nonneg y0 (sub_nonneg.mpr y1)]

end numbers

/-- **The numbers of the step rule for nearly Gaussian scores.** Gaussian scores have `κ = 1 + 2 λ_max(Σ₁) / tr Σ₁`, which is
above one, so `CutSharp.rule_num` does not cover them. This version allows `κ ≤ 6/5`, which holds when `tr Σ₁ ≥ 10 λ_max(Σ₁)`.
The half batch has at least eight draws. -/
theorem rule_num_gauss {J : Type*} [Fintype J] {κ : ℝ} (hN : 8 ≤ Fintype.card J) (κ1 : κ ≤ 6 / 5) :
    0.4 + StepRule.zeta J κ 0.8 < 6 ∧ 1.146 * (1 - (0.4 + StepRule.zeta J κ 0.8) / 6)⁻¹ ≤ 1.49 := by
  have N8 : (8 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have a : StepRule.zeta J κ 0.8 ≤ 0.96 := by
    unfold StepRule.zeta
    obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
    rw [← hN'] at N8 ⊢
    have p : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have q : κ * (1 - 1 / N) ≤ 6 / 5 * (1 - 1 / N) := mul_le_mul_of_nonneg_right κ1 p
    have r : 1 / (N - 1) ≤ 6 / 5 * (1 / N) := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  refine ⟨by linarith, ?_⟩
  have b : 0.7733 ≤ 1 - (0.4 + StepRule.zeta J κ 0.8) / 6 := by linarith
  have c := inv_anti₀ (by norm_num) b
  calc _ ≤ 1.146 * (0.7733 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left c (by norm_num)
    _ ≤ 1.49 := by norm_num

/-- Gaussian scores satisfy the condition of `rule_num_gauss` when the total noise is at least ten times the largest
eigenvalue. -/
theorem gauss_kappa {l t : ℝ} (t0 : 0 < t) (h : 10 * l ≤ t) : 1 + 2 * l / t ≤ 6 / 5 := by
  have : 2 * l / t ≤ 1 / 5 := by rw [div_le_iff₀ t0]; linarith
  linarith

end RTS.HeavyTail
