import RTS.LargeData.DataSets.LossesGiveAssumptions
import RTS.LargeData.Window.LargeDataWarmUp

/-!
# The warm-up with the Hessian of the loss at the start (paper: `thm:large-data`, part (iii), `alg:directional`)

`BigWarm.main` allows any symmetric positive definite matrix with eigenvalues at most `N Λ` in the power iteration of the warm-up. The algorithm uses the Hessian of the total loss at
the start `q₀`. For losses with three derivatives near the mode this matrix satisfies the conditions with `Λ = κ` as soon as the number of data is large (`start_hess`), because `q₀`
is close to the mode. The theorem `main` is `BigWarm.main` for such losses, with this Hessian and with no other matrix than the ones that the losses define.

* `Smooth`: a data set whose losses have three bounded derivatives in a ball around the mode;
* `hess_sum`: the Hessian of the total loss is the sum of the Hessians of the losses;
* `start_hess`: the Hessian at the start;
* `main`: the warm-up of the algorithm and the run after it.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigDataHess

open BigData BigDefs BigWin
open BatchVar (pr)
open CutSharp (pp)

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section smooth

variable [CompleteSpace E] {ι : Type*} [Fintype ι]

/-- **A data set with smooth losses.** The losses have a continuous gradient everywhere. In the ball of radius `r` around the mode `m` they have three continuous derivatives with norms
at most `κ`. The mean Hessian at the mode has the lower bound `l`, and the mean of the squares of the gradients at the mode has the lower bound `ς`. -/
structure Smooth (L : ι → E → ℝ) (m : E) (κ l ς r : ℝ) : Prop where
  κ1 : 1 ≤ κ
  l0 : 0 < l
  ς0 : 0 < ς
  r0 : 0 < r
  c1 : ∀ i, ContDiff ℝ 1 (L i)
  c3 : ∀ i x, ‖x - m‖ ≤ r → ContDiffAt ℝ 3 (L i) x
  bd : ∀ i x, ‖x - m‖ ≤ r → ∀ k ∈ Icc 1 3, ‖iteratedFDeriv ℝ k (L i) x‖ ≤ κ
  mode : ∑ i, gradient (L i) m = 0
  low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪hess L m x, x⟫
  fisher : ∀ x, Fintype.card ι * (ς * ‖x‖ ^ 2) ≤ ∑ i, ⟪gradient (L i) m, x⟫ ^ 2

variable {L : ι → E → ℝ} {m : E} {κ l ς r : ℝ}

theorem Smooth.data (D : Smooth L m κ l ς r) : Data (fun i => gradient (L i)) m (hess L m) κ l ς r :=
  of_smooth D.κ1 D.l0 D.ς0 D.r0 D.c1 D.c3 D.bd D.mode D.low D.fisher

/-- The Hessian of the total loss at the point `q`. -/
noncomputable def total (L : ι → E → ℝ) (q : E) : E →L[ℝ] E := fderiv ℝ (gradient fun x => ∑ i, L i x) q

/-- The Hessian of the total loss is the sum of the Hessians of the losses. -/
theorem hess_sum (c1 : ∀ i, ContDiff ℝ 1 (L i)) {q : E} (c3 : ∀ i, ContDiffAt ℝ 3 (L i) q) (x : E) : total L q x = ∑ i, fderiv ℝ (gradient (L i)) q x := by
  have a : gradient (fun x => ∑ i, L i x) = fun x => ∑ i, gradient (L i) x := by
    funext x
    rw [grad_eq, Function.comp_apply, fderiv_fun_sum fun i _ => ((c1 i).differentiable (by norm_num)).differentiableAt, _root_.map_sum]; rfl
  rw [total, a, fderiv_fun_sum fun i _ => (grad_diff (c3 i)).differentiableAt, _root_.sum_apply]

/-- **The Hessian of the total loss at a point near the mode** is symmetric, positive definite and at most `N κ`. -/
theorem near_hess (D : Smooth L m κ l ς r) (n0 : 0 < Fintype.card ι) {q : E} (hq : ‖q - m‖ ≤ r) (hl : κ * ‖q - m‖ < l) :
    (∀ x y, ⟪total L q x, y⟫ = ⟪x, total L q y⟫) ∧ (∀ x, x ≠ 0 → 0 < ⟪total L q x, x⟫) ∧ ∀ x, ⟪total L q x, x⟫ ≤ Fintype.card ι * κ * ‖x‖ ^ 2 := by
  have mm : ‖m - m‖ ≤ r := by simpa using D.r0.le
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n0
  have e := hess_sum D.c1 fun i => D.c3 i q hq
  refine ⟨fun x y => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [e, e, sum_inner, inner_sum]
    exact sum_congr rfl fun i _ => hess_symm (D.c3 i q hq) x y
  · have x0 : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.mpr hx; positivity
    have one : ∀ i, ⟪fderiv ℝ (gradient (L i)) m x, x⟫ - κ * ‖q - m‖ * ‖x‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (L i)) q x, x⟫ := fun i => by
      have a : ‖fderiv ℝ (gradient (L i)) q - fderiv ℝ (gradient (L i)) m‖ ≤ κ * ‖q - m‖ :=
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Metric.closedBall m r)
          (fun w hw => (hess_diff (D.c3 i w (by rwa [mem_closedBall_iff_norm] at hw))).hasFDerivWithinAt)
          (fun w hw => by rw [norm_third]; exact D.bd i w (by rwa [mem_closedBall_iff_norm] at hw) 3 (by simp)) (convex_closedBall m r)
          (by rwa [mem_closedBall_iff_norm]) (by rwa [mem_closedBall_iff_norm])
      have b := (abs_le.mp (abs_real_inner_le_norm ((fderiv ℝ (gradient (L i)) q - fderiv ℝ (gradient (L i)) m) x) x)).1
      have c := (fderiv ℝ (gradient (L i)) q - fderiv ℝ (gradient (L i)) m).le_of_opNorm_le a x
      have d := mul_le_mul_of_nonneg_right c (norm_nonneg x)
      rw [_root_.sub_apply, inner_sub_left] at b
      rw [_root_.sub_apply] at d
      nlinarith
    have s := sum_le_sum fun i (_ : i ∈ univ) => one i
    have h := D.low x
    rw [hess_apply, real_inner_smul_left, sum_inner, le_inv_mul_iff₀ N0] at h
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at s
    rw [e, sum_inner]
    have t := mul_pos N0 (mul_pos (sub_pos.mpr hl) x0)
    nlinarith
  · rw [e, sum_inner]
    refine (sum_le_sum fun i _ => ?_).trans (le_of_eq (show ∑ _i : ι, κ * ‖x‖ ^ 2 = _ by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]))
    have c := (fderiv ℝ (gradient (L i)) q).le_of_opNorm_le ((norm_hess _ _).trans_le (D.bd i q hq 2 (by simp))) x
    calc _ ≤ ‖fderiv ℝ (gradient (L i)) q x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ κ * ‖x‖ * ‖x‖ := by gcongr
      _ = _ := by ring

end smooth

/-- **The Hessian at the start.** The start `q₀` is within `C₀ N ^ (-1/2)` of the mode, and the number `N₀` depends only on the constants of the data set and on `C₀`. -/
theorem start_hess [CompleteSpace E] (κ l r C₀ : ℝ) : ∃ N₀ : ℕ, ∀ {ς : ℝ} {ι : Type u} [Fintype ι], N₀ ≤ Fintype.card ι → ∀ {L : ι → E → ℝ} {m : E}, Smooth L m κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ →
      (∀ x y, ⟪total L q₀ x, y⟫ = ⟪x, total L q₀ y⟫) ∧ (∀ x, x ≠ 0 → 0 < ⟪total L q₀ x, x⟫) ∧ ∀ x, ⟪total L q₀ x, x⟫ ≤ Fintype.card ι * κ * ‖x‖ ^ 2 := by
  refine ⟨⌈(C₀ / r) ^ 2 + (κ * C₀ / l) ^ 2⌉₊ + 1, fun {ς ι} _ hn {L m} D q₀ hq => ?_⟩
  have n0 : 0 < Fintype.card ι := by omega
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n0
  have s0 : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr N0
  have big : (C₀ / r) ^ 2 + (κ * C₀ / l) ^ 2 < Fintype.card ι := by
    have : (⌈(C₀ / r) ^ 2 + (κ * C₀ / l) ^ 2⌉₊ : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hn
    linarith [Nat.le_ceil ((C₀ / r) ^ 2 + (κ * C₀ / l) ^ 2)]
  have C00 : 0 ≤ C₀ := le_trans (by positivity) hq
  have κ0 : 0 < κ := zero_lt_one.trans_le D.κ1
  have r0 := D.r0
  have l0 := D.l0
  have a : C₀ / r < √(Fintype.card ι : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg (κ * C₀ / l)])
  have b : κ * C₀ / l < √(Fintype.card ι : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg (C₀ / r)])
  rw [div_lt_iff₀ D.r0] at a
  rw [div_lt_iff₀ D.l0] at b
  refine near_hess D n0 (le_of_mul_le_mul_left (hq.trans a.le) s0) (lt_of_mul_lt_mul_left ?_ s0.le)
  calc √(Fintype.card ι : ℝ) * (κ * ‖q₀ - m‖) = κ * (√(Fintype.card ι : ℝ) * ‖q₀ - m‖) := by ring
    _ ≤ κ * C₀ := by gcongr
    _ < _ := b

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {J : Type w} [Fintype J] [DecidableEq J]

/-- **The algorithm with its warm-up on a large data set with smooth losses.** The start is `q₀` with a standard normal velocity. The step `ĥ` comes from `R` batches at `q₀` and from ten steps of
power iteration with the Hessian of the total loss at `q₀`. Except with probability `exp (-c R)` it is at least `β₀ / N`, and with `ĥ` and every smaller step down to `β₀ / N` the run is close to the
stationary law of the reference chain between `T₀ N` and `T N` steps. The mean of this law is the mode, and its covariance is between `0.841` and `1.146` times the inverse of the Hessian of the total
loss at the mode. -/
theorem main (hN : 2 ≤ Fintype.card J) {κ l ς r γ₀ γ₁ C₀ : ℝ} (γ0 : 0 < γ₀) : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ,
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {L : ι → E → ℝ} {m : E}, Smooth L m κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ γ, γ₀ ≤ γ → γ ≤ γ₁ → ∀ R : ℕ,
    (WarmUp.draws R ν E).real {ω | ¬ (β₀ ≤ Fintype.card ι * WarmUp.step (fun i => err (fun i => gradient (L i)) i q₀) (total L q₀) γ ω ∧
      ∀ h, β₀ ≤ Fintype.card ι * h → h ≤ WarmUp.step (fun i => err (fun i => gradient (L i)) i q₀) (total L q₀) γ ω →
        Win (fun i => gradient (L i)) m (hess L m) q₀ ν h γ ((dirac q₀).prod (stdGaussian E)) 0.841 1.146 ε T₀ T)} ≤ exp (-(c * R)) := by
  obtain ⟨β₀, c, β0, c0, k⟩ := BigWarm.main.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (γ₁ := γ₁) (C₀ := C₀) (Λ := κ) hN γ0
  refine ⟨β₀, c, β0, c0, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, k⟩ := k ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, k⟩ := k T
  obtain ⟨N₂, s⟩ := start_hess.{u, v} (E := E) κ l r C₀
  refine ⟨max N₁ N₂, ?_⟩
  intro ι _ _ _ hn L m D q₀ hq ν _ hν γ g0 g1 R
  obtain ⟨s1, s2, s3⟩ := s ((le_max_right _ _).trans hn) D q₀ hq
  exact k ((le_max_left _ _).trans hn) D.data q₀ hq ν hν γ g0 g1 (total L q₀) s1 s2 s3 R

end RTS.BigDataHess
