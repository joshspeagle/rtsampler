import RTS.Basics.Analysis.PowerIteration
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# Power iteration from a unit start and from a random start (paper: `lem:power` and the text after it)
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace RTS.PowerStart

open PowerIter

section operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `lem:power`: for a symmetric, positive semidefinite `H` with largest eigenvalue `Λ` and unit
eigenvector `e`, the Rayleigh quotient `r` of `H` at `Hᵏ u` satisfies `α Λ^(2k+1) ≤ r^(2k+1)` and
`r ≤ Λ`, where `α = (u · e)²`. -/
theorem rayleigh_pow (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, H x⟫) {Λ : ℝ}
    (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → μ ≤ Λ) {e u : E} (he : ‖e‖ = 1) (hHe : H e = Λ • e)
    (hu : ‖u‖ = 1) (k : ℕ) (hk : (H ^ k) u ≠ 0) {r : ℝ}
    (hr : r = ⟪(H ^ k) u, H ((H ^ k) u)⟫ / ‖(H ^ k) u‖ ^ 2) :
    r ≤ Λ ∧ 0 ≤ r ∧ ⟪u, e⟫ ^ 2 * Λ ^ (2 * k + 1) ≤ r ^ (2 * k + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n := ⟨_, rfl⟩
  let b := hH.eigenvectorBasis hn
  let l := hH.eigenvalues hn
  have hb : ∀ i, H (b i) = l i • b i := fun i => hH.apply_eigenvectorBasis hn i
  have bn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have b0 : ∀ i, b i ≠ 0 := fun i h => by have := bn i; rw [h, norm_zero] at this; norm_num at this
  have l0 : ∀ i, 0 ≤ l i := fun i => by
    have := hp (b i)
    rwa [hb, inner_smul_right, real_inner_self_eq_norm_sq, bn, one_pow, mul_one] at this
  have lΛ : ∀ i, l i ≤ Λ := fun i => hΛ _ _ (b0 i) (hb i)
  -- coordinates of the iterates
  have co : ∀ (k : ℕ) (x : E) i, ⟪b i, (H ^ k) x⟫ = l i ^ k * ⟪b i, x⟫ := fun k x i => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ← hH, hb, real_inner_smul_left, ih, pow_succ]; ring
  let a : Fin n → ℝ := fun i => ⟪b i, u⟫ ^ 2
  have a0 : ∀ i, 0 ≤ a i := fun i => sq_nonneg _
  have par : ∀ x y : E, ⟪x, y⟫ = ∑ i, ⟪b i, x⟫ * ⟪b i, y⟫ := fun x y => by
    rw [← b.sum_inner_mul_inner x y]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm]
  have a1 : ∑ i, a i = 1 := by
    have := par u u
    rw [real_inner_self_eq_norm_sq, hu] at this
    simp only [a, sq]; linarith
  have m0 : mom a l (2 * k) = ‖(H ^ k) u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, par, mom]
    exact sum_congr rfl fun i _ => by rw [co]; simp only [a]; ring
  have m1 : mom a l (2 * k + 1) = ⟪(H ^ k) u, H ((H ^ k) u)⟫ := by
    rw [par, mom]
    refine sum_congr rfl fun i _ => ?_
    rw [← hH, hb, real_inner_smul_left, co]; simp only [a]; ring
  have hpos : 0 < mom a l (2 * k) := by rw [m0]; positivity
  obtain ⟨p1, -⟩ := power a0 a1 l0 (2 * k) hpos lΛ
  have p2 := power_sum a0 a1 l0 (2 * k) hpos
  rw [m0, m1, ← hr] at p1 p2
  rw [← m1] at p2
  refine ⟨p1, ?_, le_trans ?_ p2⟩
  · rw [hr]; exact div_nonneg (hp _) (sq_nonneg _)
  -- the part along `e`
  have Λ0 : 0 ≤ Λ := by
    have := hp e
    rwa [hHe, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at this
  have eig : ∀ i, ⟪b i, e⟫ * √(Λ ^ (2 * k + 1)) = ⟪b i, e⟫ * √(l i ^ (2 * k + 1)) := fun i => by
    have h1 : l i * ⟪b i, e⟫ = Λ * ⟪b i, e⟫ := by
      rw [← real_inner_smul_left, ← hb, hH, hHe, inner_smul_right]
    rcases eq_or_ne ⟪b i, e⟫ 0 with h | h
    · rw [h]; simp
    · rw [mul_right_cancel₀ h h1]
  have h1 : ⟪u, e⟫ * √(Λ ^ (2 * k + 1)) = ∑ i, (⟪b i, u⟫ * √(l i ^ (2 * k + 1))) * ⟪b i, e⟫ := by
    rw [par, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, eig]; ring
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun i => ⟪b i, u⟫ * √(l i ^ (2 * k + 1))) fun i => ⟪b i, e⟫
  have h3 : ∑ i, ⟪b i, e⟫ ^ 2 = 1 := by
    have := par e e
    rw [real_inner_self_eq_norm_sq, he] at this
    simp only [sq]; linarith
  have h4 : ∑ i, (⟪b i, u⟫ * √(l i ^ (2 * k + 1))) ^ 2 = mom a l (2 * k + 1) :=
    sum_congr rfl fun i _ => by rw [mul_pow, sq_sqrt (pow_nonneg (l0 i) _)]
  rw [← h1, h3, mul_one, h4, mul_pow, sq_sqrt (pow_nonneg Λ0 _)] at h2
  exact h2

/-- `lem:power` in the form of the paper. -/
theorem rayleigh (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, H x⟫) {Λ : ℝ}
    (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → μ ≤ Λ) {e u : E} (he : ‖e‖ = 1) (hHe : H e = Λ • e)
    (hu : ‖u‖ = 1) (k : ℕ) (hk : (H ^ k) u ≠ 0) {r : ℝ}
    (hr : r = ⟪(H ^ k) u, H ((H ^ k) u)⟫ / ‖(H ^ k) u‖ ^ 2) :
    (⟪u, e⟫ ^ 2) ^ (1 / (2 * k + 1) : ℝ) * Λ ≤ r ∧ r ≤ Λ := by
  obtain ⟨h1, h2, h3⟩ := rayleigh_pow H hH hp hΛ he hHe hu k hk hr
  refine ⟨?_, h1⟩
  have Λ0 : 0 ≤ Λ := h2.trans h1
  refine le_of_pow_le_pow_left₀ (n := 2 * k + 1) (by omega) h2 (le_trans (le_of_eq ?_) h3)
  rw [mul_pow, ← rpow_natCast ((⟪u, e⟫ ^ 2) ^ (1 / (2 * k + 1) : ℝ)), ← rpow_mul (sq_nonneg _)]
  congr 1
  rw [show (1 / (2 * k + 1) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp, rpow_one]

/-- The step `h ≤ 0.4 r^(-1/2)` after ten iterations satisfies `h² Λ < 2` when `α ≥ 10⁻²²`. -/
theorem step_stable {α Λ r h : ℝ} (hα : (10 : ℝ)⁻¹ ^ 22 ≤ α) (hr : 0 < r) (hh : h ^ 2 * r ≤ 0.16)
    (hp : α * Λ ^ 21 ≤ r ^ 21) (hΛ : 0 ≤ Λ) : h ^ 2 * Λ < 2 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : (2 : ℝ) ^ 21 ≤ (h ^ 2 * Λ) ^ 21 := pow_le_pow_left₀ (by norm_num) hc 21
  have h2 : (h ^ 2 * r) ^ 21 ≤ 0.16 ^ 21 := pow_le_pow_left₀ (by positivity) hh 21
  have h3 : α * (h ^ 2 * Λ) ^ 21 ≤ (h ^ 2 * r) ^ 21 := by
    rw [mul_pow, mul_pow]
    calc _ = (h ^ 2) ^ 21 * (α * Λ ^ 21) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have h4 : (10 : ℝ)⁻¹ ^ 22 * 2 ^ 21 ≤ 0.16 ^ 21 := by
    calc _ ≤ α * (h ^ 2 * Λ) ^ 21 := mul_le_mul hα h1 (by positivity) (le_trans (by positivity) hα)
      _ ≤ _ := h3.trans h2
  norm_num at h4

end operator

section random

theorem small_ball {s : ℝ} (hs : 0 ≤ s) :
    gaussianReal 0 1 {y | |y| < s} ≤ ENNReal.ofReal (√(2 / π) * s) := by
  have hset : {y : ℝ | |y| < s} = Set.Ioo (-s) s := by ext y; simp [abs_lt]
  rw [hset, gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Set.Ioo (-s) s, gaussianPDF 0 1 x ≤ ∫⁻ _ in Set.Ioo (-s) s, ENNReal.ofReal (√(2 * π))⁻¹ := by
        refine lintegral_mono fun x => ?_
        rw [gaussianPDF, gaussianPDFReal]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [NNReal.coe_one, mul_one]
        exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
          have := sq_nonneg (x - 0); linarith [this]))
    _ = _ := by
        rw [setLIntegral_const, volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [sqrt_mul (by norm_num), sqrt_div (by norm_num)]
        have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
        have : √π ≠ 0 := by positivity
        have : √2 ≠ 0 := by positivity
        field_simp
        rw [sq, h2]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a uniformly random direction `u = ξ/|ξ|` in dimension `D = n + 1`, the squared component
along a unit vector is below `t` with probability at most `√(t D)`. -/
theorem random_start {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {e : E} (he : ‖e‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    stdGaussian E {ξ | ⟪ξ, e⟫ ^ 2 < t * ‖ξ‖ ^ 2} ≤ ENNReal.ofReal √(t * (n + 1)) := by
  set N := gaussianReal 0 1
  let A : Set (ℝ × ℝ) := {p | p.1 ^ 2 < t * (p.1 ^ 2 + p.2)}
  have mA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have hv := ChiMoments.law_pair hn he
  have e1 : stdGaussian E {ξ | ⟪ξ, e⟫ ^ 2 < t * ‖ξ‖ ^ 2} =
      (stdGaussian E).map (fun ξ => (⟪ξ, e⟫, ‖ξ‖ ^ 2 - ⟪ξ, e⟫ ^ 2)) A := by
    rw [Measure.map_apply (by fun_prop) mA]
    congr 1; ext ξ; simp [A]
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => N) 0).map_eq
  let g : ℝ × (Fin n → ℝ) → ℝ × ℝ := fun p => (p.1, ∑ k, p.2 k ^ 2)
  have mg : Measurable g := by fun_prop
  have e2 : (Measure.pi fun _ : Fin (n + 1) => N).map (fun y => (y 0, ∑ k : Fin n, y k.succ ^ 2)) =
      (N.prod (Measure.pi fun _ : Fin n => N)).map g := by
    rw [← mp, Measure.map_map mg (MeasurableEquiv.measurable _)]
    rfl
  rw [e1, hv, e2, Measure.map_apply mg mA, Measure.prod_apply_symm (mg mA)]
  have h1t : 0 < 1 - t := by linarith
  -- the squared length across `e`
  have hX : ∀ k : Fin n, HasLaw (fun y : Fin n → ℝ => y k) N (Measure.pi fun _ => N) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval (fun _ : Fin n => N) k).map_eq⟩
  have hi : iIndepFun (fun (k : Fin n) (y : Fin n → ℝ) => y k) (Measure.pi fun _ => N) :=
    iIndepFun_pi (μ := fun _ : Fin n => N) (X := fun _ x => x) (fun _ => aemeasurable_id)
  obtain ⟨m2, m1, -⟩ := ChiMoments.sum_sq hX hi
  rw [Fintype.card_fin] at m1
  have T0 : ∀ y : Fin n → ℝ, 0 ≤ ∑ k, y k ^ 2 := fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have mT : Measurable fun y : Fin n → ℝ => √(∑ k, y k ^ 2) := by fun_prop
  have iT : Integrable (fun y : Fin n → ℝ => √(∑ k, y k ^ 2) ^ 2) (Measure.pi fun _ : Fin n => N) := by
    simp only [sq_sqrt (T0 _)]; exact m2.integrable (by norm_num)
  have L2 := (memLp_two_iff_integrable_sq mT.aestronglyMeasurable).mpr iT
  have hT := integral_abs_le_sqrt L2
  simp only [sq_sqrt (T0 _), m1, abs_of_nonneg (sqrt_nonneg _)] at hT
  set c := √(2 / π) * √(t / (1 - t))
  calc ∫⁻ y, N ((fun x => (x, y)) ⁻¹' (g ⁻¹' A)) ∂(Measure.pi fun _ : Fin n => N)
      ≤ ∫⁻ y, ENNReal.ofReal (c * √(∑ k, y k ^ 2)) ∂(Measure.pi fun _ : Fin n => N) := by
        refine lintegral_mono fun y => ?_
        have hs : 0 ≤ t / (1 - t) * ∑ k, y k ^ 2 := by have := T0 y; positivity
        refine (measure_mono fun x hx => ?_).trans ((small_ball (sqrt_nonneg (t / (1 - t) * ∑ k, y k ^ 2))).trans
          (le_of_eq ?_))
        · have hx : x ^ 2 < t * (x ^ 2 + ∑ k, y k ^ 2) := hx
          show |x| < _
          rw [← sqrt_sq_eq_abs]
          refine sqrt_lt_sqrt (sq_nonneg _) ?_
          rw [div_mul_eq_mul_div, lt_div_iff₀ h1t]; linarith
        · rw [sqrt_mul (by positivity), ← mul_assoc]
    _ = ENNReal.ofReal (∫ y, c * √(∑ k, y k ^ 2) ∂(Measure.pi fun _ : Fin n => N)) :=
        (ofReal_integral_eq_lintegral_ofReal ((L2.integrable (by norm_num)).const_mul c)
          (.of_forall fun y => by positivity)).symm
    _ ≤ _ := by
        rw [integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hT (by positivity)).trans ?_)
        simp only [c]
        rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
        refine sqrt_le_sqrt ?_
        have hπ := pi_gt_three
        have h2 : 2 / π * (1 / (1 - t)) ≤ 1 := by
          rw [div_mul_div_comm, div_le_one (by positivity)]; nlinarith
        calc 2 / π * (t / (1 - t)) * n = (2 / π * (1 / (1 - t))) * (t * n) := by ring
          _ ≤ 1 * (t * n) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ ≤ _ := by nlinarith

end random

end RTS.PowerStart
