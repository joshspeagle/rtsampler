import RTS.Bias.AveragedStep.KickRapidityExpansion

/-!
# Mean effect of isotropic noise in one kick (paper: `thm:averaged`, `lem:onestep-noise`, `lem:g4`)

`jac w u = Z^{-n}` with `n = D - 1` is the Jacobian of a kick with rapidity vector `w`. For
`w = W + t ζ`, `ζ ~ N(0, I)`, `a = u·W`, `m = σ·W`, `β = σ·u` and uniformly for bounded `W`, `t`, `σ`, `M`,
`AvgKickMean` proves three expansions:

* `mean_Q`: `E jac - jac = ½ t² (2n²/3 a + n(2n+1)/3 (|W|² - (n+1) a²)) + O(t² (|W| + t)³)`,
* `mean_V`: `E (σ·K) jac - (σ·K) jac = ½ t² (-n β - (5n+3)/3 (m - (n+1) a β)) + O(t² (|W| + t)²)`,
* `mean_G`: `E M[K,K] jac - M[K,K] jac = t² (tr M - (n+1) M[u,u]) + O(t² (|W| + t))`.

This module has the Taylor polynomials `PQ`, `PV`, `PG` along rays and their second differences. They come from the
ray equations `s' = p`, `p' = -2 s p` for `s = K·w`,
`p = |w|² - s²`, and `(jac)' = -n s jac`.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgRay

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand

/-! ### Homogeneous functions -/

/-- A continuous function that is homogeneous with weights `1, 2, 0, 1, 2` is bounded by its degree. -/
theorem hom_bound {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (k : ℕ)
    (hom : ∀ r s p x y z, f (r * s) (r ^ 2 * p) x (r * y) (r ^ 2 * z) = r ^ k * f s p x y z) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r s p x y z, 0 ≤ r → |s| ≤ r → |p| ≤ r ^ 2 → |x| ≤ B → |y| ≤ B * r →
      |z| ≤ B * r ^ 2 → |f s p x y z| ≤ C * r ^ k := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Metric.closedBall 0 (max 1 |B|)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ × ℝ × ℝ) (max 1 |B|)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨|C|, abs_nonneg _, fun r s p x y z r0 hs hp hx hy hz => ?_⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans hx
  have BB : B ≤ max 1 |B| := (le_abs_self B).trans (le_max_right _ _)
  have q : ∀ {y b c : ℝ}, 0 ≤ b → 0 ≤ c → |y| ≤ c * b → |y / b| ≤ c ∧ y = b * (y / b) :=
    fun {y b c} hb hc h => by
      rcases hb.eq_or_lt with h0 | h0
      · subst h0
        have : y = 0 := abs_nonpos_iff.mp (by simpa using h)
        subst this; simpa using hc
      · constructor
        · rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact h
        · field_simp
  obtain ⟨s1, s2⟩ := q r0 zero_le_one (by simpa using hs)
  obtain ⟨p1, p2⟩ := q (sq_nonneg r) zero_le_one (by simpa using hp)
  obtain ⟨y1, y2⟩ := q r0 B0 hy
  obtain ⟨z1, z2⟩ := q (sq_nonneg r) B0 hz
  have key := hC (s / r, p / r ^ 2, x, y / r, z / r ^ 2) (by
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (s1.trans (le_max_left _ _)) (max_le (p1.trans (le_max_left _ _))
      (max_le (hx.trans BB) (max_le (y1.trans BB) (z1.trans BB)))))
  simp only [Real.norm_eq_abs] at key
  rw [s2, p2, y2, z2, hom, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ k)]
  calc _ ≤ r ^ k * |C| := mul_le_mul_of_nonneg_left (key.trans (le_abs_self C)) (by positivity)
    _ = _ := mul_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `n = D - 1`. -/
local notation "nn" => (cod E : ℝ)

theorem jac_zero (u : Dir E) : jac 0 u = 1 := by simp [jac, ZK, Z]

theorem jac_le (w : E) (u : Dir E) : jac w u ≤ exp (nn * ‖w‖) := by
  rw [jac]
  gcongr
  have := abs_le.mp (abs_log_ZK w u)
  have c0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  nlinarith [this.1]

theorem d_jac (w : E) (u : Dir E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => jac (t • w) u) (-(nn * sr w u t) * jac (t • w) u) t := by
  have h := ((hasDerivAt_log_ZK w u t).const_mul nn).fun_neg.exp
  refine h.congr_deriv ?_
  rw [jac, sr]; ring

/-! ### Taylor polynomials along rays -/

/-- Coefficients of the derivatives of `jac` along a ray. -/
noncomputable def cQ (n : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, s, _ => -(n * s)
  | 2, s, p => n ^ 2 * s ^ 2 - n * p
  | 3, s, p => -(n ^ 3 * s ^ 3) + (3 * n ^ 2 + 2 * n) * (s * p)
  | 4, s, p => n ^ 4 * s ^ 4 - (6 * n ^ 3 + 8 * n ^ 2 + 4 * n) * (s ^ 2 * p) + (3 * n ^ 2 + 2 * n) * p ^ 2
  | _, s, p => 4 * n ^ 4 * s ^ 3 * p - (6 * n ^ 3 + 8 * n ^ 2 + 4 * n) * (2 * s * p ^ 2 - 2 * s ^ 3 * p) -
      4 * (3 * n ^ 2 + 2 * n) * s * p ^ 2 - n * s * (n ^ 4 * s ^ 4 -
        (6 * n ^ 3 + 8 * n ^ 2 + 4 * n) * (s ^ 2 * p) + (3 * n ^ 2 + 2 * n) * p ^ 2)

/-- Coefficients of the derivatives of `(σ·K) jac` along a ray, with `g = σ·K`, `m = σ·w`. -/
noncomputable def cV (n : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, g, _ => g
  | 1, s, _, g, m => m - (n + 1) * (s * g)
  | 2, s, p, g, m => -((n + 1) * (p * g)) - (2 * n + 1) * m * s + (n + 1) ^ 2 * (s ^ 2 * g)
  | 3, s, p, g, m => (n + 1) * (3 * n + 5) * (s * p * g) - (3 * n + 2) * m * p +
      (3 * n ^ 2 + 3 * n + 1) * m * s ^ 2 - (n + 1) ^ 3 * (s ^ 3 * g)
  | _, s, p, g, m => (n + 1) * (3 * n + 5) * ((p * p + s * (-(2 * s * p))) * g + s * p * (m - s * g)) -
      (3 * n + 2) * m * (-(2 * s * p)) + (3 * n ^ 2 + 3 * n + 1) * m * (2 * s * p) -
      (n + 1) ^ 3 * (3 * s ^ 2 * p * g + s ^ 3 * (m - s * g)) - n * s * ((n + 1) * (3 * n + 5) * (s * p * g) -
        (3 * n + 2) * m * p + (3 * n ^ 2 + 3 * n + 1) * m * s ^ 2 - (n + 1) ^ 3 * (s ^ 3 * g))

/-- Coefficients of the derivatives of `M[K,K] jac` along a ray, with `g = M[K,K]`, `j = M[K,w]`,
`m = M[w,w]`. -/
noncomputable def cG (n : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, g, _, _ => g
  | 1, s, _, g, j, _ => 2 * j - (n + 2) * (s * g)
  | 2, s, p, g, j, m => 2 * m - (4 * n + 6) * (s * j) - (n + 2) * (p * g) + (n + 2) ^ 2 * (s ^ 2 * g)
  | _, s, p, g, j, m => -((4 * n + 6) * (p * j + s * (m - s * j))) -
      (n + 2) * (-(2 * s * p) * g + p * (2 * j - 2 * (s * g))) +
      (n + 2) ^ 2 * (2 * s * p * g + s ^ 2 * (2 * j - 2 * (s * g))) - n * s * (2 * m - (4 * n + 6) * (s * j) -
        (n + 2) * (p * g) + (n + 2) ^ 2 * (s ^ 2 * g))

section ray
variable (w : E) (u : Dir E)

theorem dQ : ∀ i < 5, ∀ t, HasDerivAt (fun t => cQ nn i (sr w u t) (pr w u t) * jac (t • w) u)
    (cQ nn (i + 1) (sr w u t) (pr w u t) * jac (t • w) u) t
  | 0, _, t => by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_mul (d_jac w u t)).congr_deriv ?_
    simp only [cQ]; ring
  | 1, _, t => by
    refine (((d_sr w u t).const_mul nn).fun_neg.fun_mul (d_jac w u t)).congr_deriv ?_
    simp only [cQ]; ring
  | 2, _, t => by
    refine ((((d_sr w u t).fun_pow 2).const_mul (nn ^ 2)).fun_sub ((d_pr w u t).const_mul nn) |>.fun_mul
      (d_jac w u t)).congr_deriv ?_
    simp only [cQ]; norm_num; ring
  | 3, _, t => by
    refine ((((d_sr w u t).fun_pow 3).const_mul (nn ^ 3)).fun_neg.fun_add
      (((d_sr w u t).fun_mul (d_pr w u t)).const_mul (3 * nn ^ 2 + 2 * nn)) |>.fun_mul
      (d_jac w u t)).congr_deriv ?_
    simp only [cQ]; norm_num; ring
  | 4, _, t => by
    refine (((((d_sr w u t).fun_pow 4).const_mul (nn ^ 4)).fun_sub
      ((((d_sr w u t).fun_pow 2).fun_mul (d_pr w u t)).const_mul (6 * nn ^ 3 + 8 * nn ^ 2 + 4 * nn))).fun_add
      (((d_pr w u t).fun_pow 2).const_mul (3 * nn ^ 2 + 2 * nn)) |>.fun_mul (d_jac w u t)).congr_deriv ?_
    simp only [cQ]; norm_num; ring

variable (σ : E)

/-- `σ·K` along the ray. -/
noncomputable def gr (t : ℝ) : ℝ := ⟪σ, (KK (t • w) u : E)⟫

theorem d_gr (t : ℝ) : HasDerivAt (gr w u σ) (⟪σ, w⟫ - sr w u t * gr w u σ t) t := by
  have h := (hasDerivAt_const t σ).inner ℝ (hasDerivAt_KK w u t)
  refine h.congr_deriv ?_
  simp only [inner_zero_left, add_zero, inner_sub_right, real_inner_smul_right, sr, gr]

theorem dV : ∀ i < 4, ∀ t, HasDerivAt
    (fun t => cV nn i (sr w u t) (pr w u t) (gr w u σ t) ⟪σ, w⟫ * jac (t • w) u)
    (cV nn (i + 1) (sr w u t) (pr w u t) (gr w u σ t) ⟪σ, w⟫ * jac (t • w) u) t
  | 0, _, t => by
    refine ((d_gr w u σ t).fun_mul (d_jac w u t)).congr_deriv ?_
    simp only [cV]; ring
  | 1, _, t => by
    refine ((((d_sr w u t).fun_mul (d_gr w u σ t)).const_mul (nn + 1)).const_sub ⟪σ, w⟫ |>.fun_mul
      (d_jac w u t)).congr_deriv ?_
    simp only [cV]; ring
  | 2, _, t => by
    refine (((((d_pr w u t).fun_mul (d_gr w u σ t)).const_mul (nn + 1)).fun_neg.fun_sub
      ((d_sr w u t).const_mul ((2 * nn + 1) * ⟪σ, w⟫))).fun_add
      ((((d_sr w u t).fun_pow 2).fun_mul (d_gr w u σ t)).const_mul ((nn + 1) ^ 2)) |>.fun_mul
      (d_jac w u t)).congr_deriv ?_
    simp only [cV]; norm_num; ring
  | 3, _, t => by
    refine ((((((d_sr w u t).fun_mul (d_pr w u t)).fun_mul (d_gr w u σ t)).const_mul
      ((nn + 1) * (3 * nn + 5))).fun_sub ((d_pr w u t).const_mul ((3 * nn + 2) * ⟪σ, w⟫))).fun_add
      (((d_sr w u t).fun_pow 2).const_mul ((3 * nn ^ 2 + 3 * nn + 1) * ⟪σ, w⟫)) |>.fun_sub
      ((((d_sr w u t).fun_pow 3).fun_mul (d_gr w u σ t)).const_mul ((nn + 1) ^ 3)) |>.fun_mul
      (d_jac w u t)).congr_deriv ?_
    simp only [cV]; norm_num; ring

variable (M : E →L[ℝ] E →L[ℝ] ℝ)

/-- `M[K,K]` along the ray. -/
noncomputable def Gr (t : ℝ) : ℝ := M (KK (t • w) u : E) (KK (t • w) u : E)
/-- `M[K,w]` along the ray. -/
noncomputable def Jr (t : ℝ) : ℝ := M (KK (t • w) u : E) w

theorem d_Gr (hM : ∀ a b, M a b = M b a) (t : ℝ) :
    HasDerivAt (Gr w u M) (2 * Jr w u M t - 2 * (sr w u t * Gr w u M t)) t := by
  have k := hasDerivAt_KK w u t
  have h := (M.hasFDerivAt.comp_hasDerivAt t k).clm_apply k
  refine h.congr_deriv ?_
  rw [hM _ (KK (t • w) u : E)]
  simp only [map_sub, map_smul, smul_eq_mul, sr, Gr, Jr, Function.comp_apply]
  ring

theorem d_Jr (hM : ∀ a b, M a b = M b a) (t : ℝ) :
    HasDerivAt (Jr w u M) (M w w - sr w u t * Jr w u M t) t := by
  have k := hasDerivAt_KK w u t
  have h := (M.hasFDerivAt.comp_hasDerivAt t k).clm_apply (hasDerivAt_const t w)
  refine h.congr_deriv ?_
  rw [hM _ w]
  simp only [map_sub, map_smul, smul_eq_mul, sr, Jr, map_zero, add_zero]
  rw [hM w (KK (t • w) u : E)]

theorem dG (hM : ∀ a b, M a b = M b a) : ∀ i < 3, ∀ t, HasDerivAt
    (fun t => cG nn i (sr w u t) (pr w u t) (Gr w u M t) (Jr w u M t) (M w w) * jac (t • w) u)
    (cG nn (i + 1) (sr w u t) (pr w u t) (Gr w u M t) (Jr w u M t) (M w w) * jac (t • w) u) t
  | 0, _, t => by
    refine ((d_Gr w u M hM t).fun_mul (d_jac w u t)).congr_deriv ?_
    simp only [cG]; ring
  | 1, _, t => by
    refine ((((d_Jr w u M hM t).const_mul 2).fun_sub
      (((d_sr w u t).fun_mul (d_Gr w u M hM t)).const_mul (nn + 2))) |>.fun_mul (d_jac w u t)).congr_deriv ?_
    simp only [cG]; ring
  | 2, _, t => by
    refine ((((((d_sr w u t).fun_mul (d_Jr w u M hM t)).const_mul (4 * nn + 6)).const_sub (2 * M w w)).fun_sub
      (((d_pr w u t).fun_mul (d_Gr w u M hM t)).const_mul (nn + 2))).fun_add
      ((((d_sr w u t).fun_pow 2).fun_mul (d_Gr w u M hM t)).const_mul ((nn + 2) ^ 2)) |>.fun_mul
      (d_jac w u t)).congr_deriv ?_
    simp only [cG]; norm_num; ring

end ray

/-! ### Taylor polynomials -/

section taylor

/-- Taylor polynomial of the Jacobian. -/
noncomputable def PQ (w u : E) : ℝ := 1 + cQ nn 1 ⟪u, w⟫ (pp w u) + 1 / 2 * cQ nn 2 ⟪u, w⟫ (pp w u) +
  1 / 6 * cQ nn 3 ⟪u, w⟫ (pp w u) + 1 / 24 * cQ nn 4 ⟪u, w⟫ (pp w u)

/-- Taylor polynomial of `(σ·K) jac`. -/
noncomputable def PV (w u σ : E) : ℝ := ⟪σ, u⟫ + cV nn 1 ⟪u, w⟫ (pp w u) ⟪σ, u⟫ ⟪σ, w⟫ +
  1 / 2 * cV nn 2 ⟪u, w⟫ (pp w u) ⟪σ, u⟫ ⟪σ, w⟫ + 1 / 6 * cV nn 3 ⟪u, w⟫ (pp w u) ⟪σ, u⟫ ⟪σ, w⟫

/-- Taylor polynomial of `M[K,K] jac`. -/
noncomputable def PG (w u : E) (M : E →L[ℝ] E →L[ℝ] ℝ) : ℝ := M u u +
  cG nn 1 ⟪u, w⟫ (pp w u) (M u u) (M u w) (M w w) + 1 / 2 * cG nn 2 ⟪u, w⟫ (pp w u) (M u u) (M u w) (M w w)

theorem jac_ray_le (w : E) (u : Dir E) {t : ℝ} (ht : |t| ≤ 1) : jac (t • w) u ≤ exp (nn * ‖w‖) := by
  refine (jac_le _ _).trans (exp_le_exp.mpr ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have c0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  gcongr
  nlinarith [norm_nonneg w]

/-- Taylor's formula along a ray for a product with the Jacobian. -/
theorem taylor_aux (w : E) (u : Dir E) (k : ℕ) (c : ℕ → ℝ → ℝ) {A : ℝ} (A0 : 0 ≤ A)
    (hd : ∀ i < k, ∀ t, HasDerivAt (fun t => c i t * jac (t • w) u) (c (i + 1) t * jac (t • w) u) t)
    (hb : ∀ t, |c k t| ≤ A * ‖w‖ ^ k) :
    |c 0 1 * jac w u - ∑ i ∈ Finset.range k, 1 / i ! * c i 0| ≤ A * ‖w‖ ^ k * exp (nn * ‖w‖) := by
  have h := chain (T := 1) (t := 1) k (f := fun i t => c i t * jac (t • w) u)
    (M := A * ‖w‖ ^ k * exp (nn * ‖w‖)) (fun i hi t _ => hd i hi t) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (jac_pos _ _)]
      exact mul_le_mul (hb t) (jac_ray_le w u ht) (jac_pos _ _).le (by positivity)) (by simp)
  simpa [jac_zero] using h

theorem taylor_Q : ∃ A, 0 ≤ A ∧ ∀ (w : E) (u : Dir E),
    |jac w u - PQ w u| ≤ A * ‖w‖ ^ 5 * exp (nn * ‖w‖) := by
  obtain ⟨A, A0, hA⟩ := hom_bound (f := fun s p _ _ _ => cQ nn 5 s p) (by simp only [cQ]; fun_prop) 5
    (fun r s p x y z => by simp only [cQ]; ring) 0
  refine ⟨A, A0, fun w u => ?_⟩
  have h := taylor_aux w u 5 (fun i t => cQ nn i (sr w u t) (pr w u t)) A0 (dQ w u) (fun t =>
    hA ‖w‖ _ _ 0 0 0 (norm_nonneg w) (b_sr w u t) (b_pr w u t) (by simp) (by simp) (by simp))
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sr0, pr0, PQ, cQ]
  norm_num [Nat.factorial]

theorem gr_zero (w : E) (u : Dir E) (σ : E) : gr w u σ 0 = ⟪σ, (u : E)⟫ := by simp [gr, KK_zero]

theorem bound_V (B : ℝ) : ∃ A, 0 ≤ A ∧ ∀ (w : E) (u : Dir E) (σ : E), ‖σ‖ ≤ B → ∀ t,
    |cV nn 4 (sr w u t) (pr w u t) (gr w u σ t) ⟪σ, w⟫| ≤ A * ‖w‖ ^ 4 := by
  obtain ⟨A, A0, hA⟩ := hom_bound (f := fun s p g m _ => cV nn 4 s p g m) (by simp only [cV]; fun_prop) 4
    (fun r s p x y z => by simp only [cV]; ring) B
  refine ⟨A, A0, fun w u σ hσ t => ?_⟩
  have B0 := (norm_nonneg σ).trans hσ
  have h1 : |gr w u σ t| ≤ B := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [norm_dir, mul_one]
  have h2 : |⟪σ, w⟫| ≤ B * ‖w‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
  exact hA ‖w‖ _ _ _ _ 0 (norm_nonneg w) (b_sr w u t) (b_pr w u t) h1 h2 (by rw [abs_zero]; positivity)

theorem sum_V (w : E) (u : Dir E) (σ : E) : ∑ i ∈ Finset.range 4, 1 / (i ! : ℝ) *
    cV nn i (sr w u 0) (pr w u 0) (gr w u σ 0) ⟪σ, w⟫ = PV w u σ := by
  rw [sr0, pr0, gr_zero, PV]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, cV]
  norm_num

theorem taylor_V (B : ℝ) : ∃ A, 0 ≤ A ∧ ∀ (w : E) (u : Dir E) (σ : E), ‖σ‖ ≤ B →
    |⟪σ, (KK w u : E)⟫ * jac w u - PV w u σ| ≤ A * ‖w‖ ^ 4 * exp (nn * ‖w‖) := by
  obtain ⟨A, A0, hA⟩ := bound_V (E := E) B
  refine ⟨A, A0, fun w u σ hσ => ?_⟩
  have h := taylor_aux w u 4 (fun i t => cV nn i (sr w u t) (pr w u t) (gr w u σ t) ⟪σ, w⟫) A0
    (fun i hi t => dV w u σ i hi t) (fun t => hA w u σ hσ t)
  rw [sum_V] at h
  have e : cV nn 0 (sr w u 1) (pr w u 1) (gr w u σ 1) ⟪σ, w⟫ = ⟪σ, (KK w u : E)⟫ := by
    rw [cV, gr, one_smul]
  rwa [e] at h

theorem Gr_zero (w : E) (u : Dir E) (M : E →L[ℝ] E →L[ℝ] ℝ) : Gr w u M 0 = M u u ∧ Jr w u M 0 = M u w := by
  simp [Gr, Jr, KK_zero]

theorem bound_G (B : ℝ) : ∃ A, 0 ≤ A ∧ ∀ (w : E) (u : Dir E) (M : E →L[ℝ] E →L[ℝ] ℝ), ‖M‖ ≤ B → ∀ t,
    |cG nn 3 (sr w u t) (pr w u t) (Gr w u M t) (Jr w u M t) (M w w)| ≤ A * ‖w‖ ^ 3 := by
  obtain ⟨A, A0, hA⟩ := hom_bound (f := fun s p g j m => cG nn 3 s p g j m) (by simp only [cG]; fun_prop) 3
    (fun r s p x y z => by simp only [cG]; ring) B
  refine ⟨A, A0, fun w u M hB t => ?_⟩
  have op : ∀ a b, |M a b| ≤ B * ‖a‖ * ‖b‖ := fun a b => by
    refine (M.le_opNorm₂ a b).trans ?_
    gcongr
  have h1 : |Gr w u M t| ≤ B := by
    refine (op _ _).trans ?_
    rw [norm_dir]; simp
  have h2 : |Jr w u M t| ≤ B * ‖w‖ := by
    refine (op _ _).trans ?_
    rw [norm_dir]; simp
  exact hA ‖w‖ _ _ _ _ _ (norm_nonneg w) (b_sr w u t) (b_pr w u t) h1 h2 ((op _ _).trans (le_of_eq (by ring)))

theorem sum_G (w : E) (u : Dir E) (M : E →L[ℝ] E →L[ℝ] ℝ) : ∑ i ∈ Finset.range 3, 1 / (i ! : ℝ) *
    cG nn i (sr w u 0) (pr w u 0) (Gr w u M 0) (Jr w u M 0) (M w w) = PG w u M := by
  rw [sr0, pr0, (Gr_zero w u M).1, (Gr_zero w u M).2, PG]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, cG]
  norm_num

theorem taylor_G (B : ℝ) : ∃ A, 0 ≤ A ∧ ∀ (w : E) (u : Dir E) (M : E →L[ℝ] E →L[ℝ] ℝ),
    (∀ a b, M a b = M b a) → ‖M‖ ≤ B →
    |M (KK w u : E) (KK w u : E) * jac w u - PG w u M| ≤ A * ‖w‖ ^ 3 * exp (nn * ‖w‖) := by
  obtain ⟨A, A0, hA⟩ := bound_G (E := E) B
  refine ⟨A, A0, fun w u M hM hB => ?_⟩
  have h := taylor_aux w u 3 (fun i t => cG nn i (sr w u t) (pr w u t) (Gr w u M t) (Jr w u M t) (M w w)) A0
    (fun i hi t => dG w u M hM i hi t) (fun t => hA w u M hB t)
  rw [sum_G] at h
  have e : cG nn 0 (sr w u 1) (pr w u 1) (Gr w u M 1) (Jr w u M 1) (M w w) = M (KK w u : E) (KK w u : E) := by
    rw [cG, Gr, one_smul]
  rwa [e] at h

end taylor

/-! ### Second differences of the Taylor polynomials -/

theorem SD_PQ (w v u : E) : SD (fun w => PQ w u) w v =
    (nn ^ 2 + nn) * ⟪u, v⟫ ^ 2 - nn * ‖v‖ ^ 2 - nn ^ 3 * ⟪u, w⟫ * ⟪u, v⟫ ^ 2 +
    (3 * nn ^ 2 + 2 * nn) / 6 * (2 * ⟪u, w⟫ * ‖v‖ ^ 2 + 4 * (⟪u, v⟫ * ⟪w, v⟫) - 6 * ⟪u, w⟫ * ⟪u, v⟫ ^ 2) +
    1 / 24 * ((nn ^ 4 + (6 * nn ^ 3 + 8 * nn ^ 2 + 4 * nn) + (3 * nn ^ 2 + 2 * nn)) *
        (12 * ⟪u, w⟫ ^ 2 * ⟪u, v⟫ ^ 2 + 2 * ⟪u, v⟫ ^ 4) -
      ((6 * nn ^ 3 + 8 * nn ^ 2 + 4 * nn) + 2 * (3 * nn ^ 2 + 2 * nn)) * (2 * ⟪u, w⟫ ^ 2 * ‖v‖ ^ 2 +
        2 * ‖w‖ ^ 2 * ⟪u, v⟫ ^ 2 + 2 * (⟪u, v⟫ ^ 2 * ‖v‖ ^ 2) + 8 * ⟪u, w⟫ * (⟪u, v⟫ * ⟪w, v⟫)) +
      (3 * nn ^ 2 + 2 * nn) * (4 * ‖w‖ ^ 2 * ‖v‖ ^ 2 + 2 * ‖v‖ ^ 4 + 8 * ⟪w, v⟫ ^ 2)) := by
  simp only [SD, PQ, cQ, pp, inner_add_right, inner_sub_right, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem SD_PV (w v u σ : E) : SD (fun w => PV w u σ) w v =
    -((nn + 1) * ⟪σ, u⟫ * (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) - (2 * nn + 1) * (⟪σ, v⟫ * ⟪u, v⟫) +
      (nn + 1) ^ 2 * ⟪σ, u⟫ * ⟪u, v⟫ ^ 2 +
    1 / 6 * ((nn + 1) * (3 * nn + 5) * ⟪σ, u⟫ *
        (2 * ⟪u, w⟫ * ‖v‖ ^ 2 + 4 * (⟪u, v⟫ * ⟪w, v⟫) - 6 * ⟪u, w⟫ * ⟪u, v⟫ ^ 2) -
      (3 * nn + 2) * (2 * ⟪σ, w⟫ * ‖v‖ ^ 2 + 4 * (⟪σ, v⟫ * ⟪w, v⟫) - 2 * ⟪σ, w⟫ * ⟪u, v⟫ ^ 2 -
        4 * ⟪u, w⟫ * (⟪σ, v⟫ * ⟪u, v⟫)) +
      (3 * nn ^ 2 + 3 * nn + 1) * (2 * ⟪σ, w⟫ * ⟪u, v⟫ ^ 2 + 4 * ⟪u, w⟫ * (⟪σ, v⟫ * ⟪u, v⟫)) -
      6 * (nn + 1) ^ 3 * ⟪σ, u⟫ * ⟪u, w⟫ * ⟪u, v⟫ ^ 2) := by
  simp only [SD, PV, cV, pp, inner_add_right, inner_sub_right, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem SD_PG (w v u : E) (M : E →L[ℝ] E →L[ℝ] ℝ) : SD (fun w => PG w u M) w v =
    2 * M v v - (4 * nn + 6) * (⟪u, v⟫ * M u v) - (nn + 2) * M u u * (‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) +
      (nn + 2) ^ 2 * M u u * ⟪u, v⟫ ^ 2 := by
  simp only [SD, PG, cG, pp, inner_add_right, inner_sub_right, norm_add_sq_real, norm_sub_sq_real,
    map_add, map_sub]
  simp only [_root_.add_apply, _root_.sub_apply]
  ring

end RTS.AvgRay
