import RTS.Models.Posteriors.FunnelNotCovered
import RTS.Models.Posteriors.HierarchicalCentered
import RTS.Models.Posteriors.HierarchicalNonCentered

/-!
# Half-normal priors on a scale, with the logarithm of the scale as coordinate (paper: `prop:funnel`)

In `MdlHier` and `MdlHierCentered` the logarithms `τ g` of the scales have normal priors. Here the scale `exp (τ g₀)` of one group has a half-normal
prior. In the coordinate `τ g₀` its potential is `exp (2 τ g₀) / (2 w₀) - τ g₀`. As `τ g₀ → -∞` the gradient of the potential of the posterior stays bounded,
but the gradient of the potential of a model tends to infinity (`MdlHierFunnel.grad_tendsto`). So these potentials are not models, for any vector field.
* `log_scale`: the general statement, for every potential that is a smooth function of the scale itself, apart from a multiple of its logarithm.
* `noncentered`, `centered`: the two hierarchical models.

`MdlHierHalf` covers half-normal priors with the scale itself as coordinate.
-/

open Real Finset Filter Topology WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlHierLog

open MdlDefs MdlNetPrior MdlHierField MdlHierFunnel

section general
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The parameters with `exp (x j)` in place of `x j`. -/
noncomputable def toScale (j : J) (x : EuclideanSpace ℝ J) : EuclideanSpace ℝ J := x + (exp (x j) - x j) • EuclideanSpace.single j 1

theorem toScale_self (j : J) (x : EuclideanSpace ℝ J) : toScale j x j = exp (x j) := by simp [toScale]

theorem toScale_ne {i j : J} (h : i ≠ j) (x : EuclideanSpace ℝ J) : toScale j x i = x i := by simp [toScale, h]

theorem toScale_single (j : J) (τ : ℝ) : toScale j (EuclideanSpace.single j τ) = EuclideanSpace.single j (exp τ) := by
  ext i
  by_cases hi : i = j
  · subst hi; rw [toScale_self]; simp
  · rw [toScale_ne hi]; simp [hi]

theorem single_eq (j : J) (τ : ℝ) : (EuclideanSpace.single j τ : EuclideanSpace ℝ J) = τ • EuclideanSpace.single j 1 := by
  ext i; by_cases hi : i = j <;> simp [hi]

theorem norm_e (j : J) : ‖(EuclideanSpace.single j 1 : EuclideanSpace ℝ J)‖ = 1 := by simp

/-- The derivative of `toScale` where the scale is `exp τ` and all other coordinates are zero. -/
theorem toScale_deriv (j : J) (τ : ℝ) : HasFDerivAt (toScale j) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ J) +
    (exp τ • (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ) - (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single j 1)) (EuclideanSpace.single j τ) := by
  have d0 : HasFDerivAt (fun x : EuclideanSpace ℝ J => x j) (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ) (EuclideanSpace.single j τ) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).hasFDerivAt
  have d1 := d0.exp
  have pj : (EuclideanSpace.single j τ : EuclideanSpace ℝ J) j = τ := by simp
  rw [pj] at d1
  exact (hasFDerivAt_id _).add ((d1.sub d0).smul_const _)

/-- The derivative of the potential of `log_scale` on the half line where all other coordinates are zero and the scale is at most one. -/
theorem bound (j : J) {L q G : EuclideanSpace ℝ J → ℝ} (dG : ContDiff ℝ 1 G) {τ : ℝ} (hτ : τ ≤ 0)
    (hq : HasFDerivAt q (0 : EuclideanSpace ℝ J →L[ℝ] ℝ) (EuclideanSpace.single j τ)) (k : ℝ)
    (hL : ∀ x, L x = q x + G (toScale j x) + k * x j) {M : ℝ} (hM : ‖fderiv ℝ G (EuclideanSpace.single j (exp τ))‖ ≤ M) :
    ‖fderiv ℝ L (EuclideanSpace.single j τ)‖ ≤ M * 2 + |k| := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans hM
  have d2 : HasFDerivAt G (fderiv ℝ G (EuclideanSpace.single j (exp τ))) (toScale j (EuclideanSpace.single j τ)) := by
    rw [toScale_single]; exact (dG.differentiable (by simp) _).hasFDerivAt
  have d0 : HasFDerivAt (fun x : EuclideanSpace ℝ J => k * x j) (k • (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ)) (EuclideanSpace.single j τ) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).hasFDerivAt.const_mul k
  have d3 := (hq.add (d2.comp (EuclideanSpace.single j τ) (toScale_deriv j τ))).add d0
  have d4 := (d3.congr_of_eventuallyEq (Eventually.of_forall hL)).fderiv
  rw [d4]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e1 : exp τ ≤ 1 := exp_le_one_iff.2 hτ
  have e0 := exp_pos τ
  have v1 : |v j| ≤ ‖v‖ := coord_le v j
  have n1 : ‖v + (exp τ * v j - v j) • (EuclideanSpace.single j 1 : EuclideanSpace ℝ J)‖ ≤ 2 * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_e, mul_one, norm_eq_abs, ← sub_one_mul, abs_mul]
    have h1 : |exp τ - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (v j), abs_nonneg (exp τ - 1)]
  have h1 := ((fderiv ℝ G (EuclideanSpace.single j (exp τ))).le_opNorm
    (v + (exp τ * v j - v j) • EuclideanSpace.single j 1)).trans (mul_le_mul hM n1 (norm_nonneg _) M0)
  have h2 : ‖k * v j‖ ≤ |k| * ‖v‖ := by
    rw [norm_mul, norm_eq_abs, norm_eq_abs]; exact mul_le_mul_of_nonneg_left v1 (abs_nonneg _)
  have h3 : ((0 : EuclideanSpace ℝ J →L[ℝ] ℝ) + (fderiv ℝ G (EuclideanSpace.single j (exp τ))).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ J) +
      (exp τ • (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ) - (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single j 1)) + k • (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ) : EuclideanSpace ℝ J →L[ℝ] ℝ) v =
      fderiv ℝ G (EuclideanSpace.single j (exp τ)) (v + (exp τ * v j - v j) • EuclideanSpace.single j 1) + k * v j := by
    simp
  rw [h3]
  calc _ ≤ M * (2 * ‖v‖) + |k| * ‖v‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-- **Potentials that are smooth in the scale itself.** The coordinate `x j` is the logarithm of a scale. The potential is `q x + G + k * x j`, where `G` is a
continuously differentiable function of the scale and the other coordinates. The derivative of `q` vanishes where all other coordinates are zero. Then the
potential is not a model, for any vector field. -/
theorem log_scale (j : J) {L q G : EuclideanSpace ℝ J → ℝ} (dG : ContDiff ℝ 1 G)
    (hq : ∀ τ : ℝ, HasFDerivAt q (0 : EuclideanSpace ℝ J →L[ℝ] ℝ) (EuclideanSpace.single j τ)) (k : ℝ)
    (hL : ∀ x, L x = q x + G (toScale j x) + k * x j) (F : EuclideanSpace ℝ J → EuclideanSpace ℝ J) : ¬ Model L F := fun h => by
  have cs : Continuous fun s : ℝ => (EuclideanSpace.single j s : EuclideanSpace ℝ J) := by
    rw [show (fun s : ℝ => (EuclideanSpace.single j s : EuclideanSpace ℝ J)) = fun s => s • EuclideanSpace.single j 1 from funext (single_eq j)]
    exact continuous_id.smul continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc.image cs).exists_bound_of_continuousOn (s := (fun s : ℝ => (EuclideanSpace.single j s : EuclideanSpace ℝ J)) '' Set.Icc 0 1)
    (f := fun y => fderiv ℝ G y) (dG.continuous_fderiv one_ne_zero).continuousOn
  have path : Tendsto (fun T : ℝ => (EuclideanSpace.single j (-T) : EuclideanSpace ℝ J)) atTop (cocompact (EuclideanSpace ℝ J)) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (tendsto_atTop_mono (fun T => ?_) tendsto_id)
    rw [dist_zero_right, single_eq, norm_smul, norm_e, mul_one, norm_neg]
    exact le_abs_self T
  obtain ⟨T, hT, T0⟩ := (((grad_tendsto h).comp path).eventually_gt_atTop ((M * 2 + |k|) ^ 2) |>.and (eventually_ge_atTop (0 : ℝ))).exists
  have hT' : -T ≤ 0 := by linarith
  exact absurd hT (not_lt.2 (pow_le_pow_left₀ (norm_nonneg _) (bound j dG hT' (hq _) k hL
    (hM _ (Set.mem_image_of_mem _ ⟨(exp_pos _).le, exp_le_one_iff.2 hT'⟩))) 2))

end general

section hierarchical
variable {A R G S : Type*} [Fintype A] [Fintype R] [Fintype G] [Fintype S] [DecidableEq G]

/-- The potential of the prior of the logarithms `τ g` of the scales. The scale `exp (τ g₀)` has the half-normal prior with the parameter `w₀`, and
`τ g ~ N(t g, w g)` for the other groups. -/
noncomputable def scales (g₀ : G) (w₀ : ℝ) (t w : G → ℝ) (τ : G → ℝ) : ℝ :=
  exp (2 * τ g₀) / (2 * w₀) - τ g₀ + ∑ g ∈ univ.erase g₀, (τ g - t g) ^ 2 / (2 * w g)

theorem cd (i : A ⊕ R ⊕ G) : ContDiff ℝ 1 fun y : Par A R G => y i := (EuclideanSpace.proj i : Par A R G →L[ℝ] ℝ).contDiff

theorem cmu (a : A) : ContDiff ℝ 1 fun y : Par A R G => mu y a := cd (.inl a)

theorem cze (r : R) : ContDiff ℝ 1 fun y : Par A R G => ze y r := cd (.inr (.inl r))

theorem cta (g : G) : ContDiff ℝ 1 fun y : Par A R G => ta y g := cd (.inr (.inr g))

theorem cmus (m v : A → ℝ) : ContDiff ℝ 1 fun y : Par A R G => ∑ a, (mu y a - m a) ^ 2 / (2 * v a) :=
  ContDiff.sum fun a _ => (((cmu a).sub contDiff_const).pow 2).div_const _

theorem ctas (g₀ : G) (w₀ : ℝ) (t w : G → ℝ) :
    ContDiff ℝ 1 fun y : Par A R G => ta y g₀ ^ 2 / (2 * w₀) + ∑ g ∈ univ.erase g₀, (ta y g - t g) ^ 2 / (2 * w g) :=
  (((cta g₀).pow 2).div_const _).add (ContDiff.sum fun g _ => (((cta g).sub contDiff_const).pow 2).div_const _)

variable [DecidableEq A] [DecidableEq R]

theorem mu_scale (g₀ : G) (x : Par A R G) (a : A) : mu (toScale (.inr (.inr g₀)) x) a = mu x a := toScale_ne (by simp) x

theorem ze_scale (g₀ : G) (x : Par A R G) (r : R) : ze (toScale (.inr (.inr g₀)) x) r = ze x r := toScale_ne (by simp) x

theorem ta_self (g₀ : G) (x : Par A R G) : ta (toScale (.inr (.inr g₀)) x) g₀ = exp (ta x g₀) := toScale_self _ x

theorem ta_ne {g g₀ : G} (h : g ≠ g₀) (x : Par A R G) : ta (toScale (.inr (.inr g₀)) x) g = ta x g := toScale_ne (by simpa using h) x

/-- The prior of the scales as a function of the scale of the group `g₀`. -/
theorem scales_eq (g₀ : G) (w₀ : ℝ) (t w : G → ℝ) (x : Par A R G) : scales g₀ w₀ t w (ta x) =
    ta (toScale (.inr (.inr g₀)) x) g₀ ^ 2 / (2 * w₀) + ∑ g ∈ univ.erase g₀, (ta (toScale (.inr (.inr g₀)) x) g - t g) ^ 2 / (2 * w g) - ta x g₀ := by
  have h1 : ∑ g ∈ univ.erase g₀, (ta (toScale (.inr (.inr g₀)) x) g - t g) ^ 2 / (2 * w g) = ∑ g ∈ univ.erase g₀, (ta x g - t g) ^ 2 / (2 * w g) :=
    sum_congr rfl fun g hg => by rw [ta_ne (ne_of_mem_erase hg)]
  rw [scales, h1, ta_self, ← exp_nat_mul]
  push_cast; ring

/-- **The non-centered hierarchical model with a half-normal prior on one scale is not a model in the coordinate `τ`**, for any vector field. -/
theorem noncentered (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, ContDiff ℝ 1 (ℓ s)) (m v : A → ℝ) (g₀ : G)
    (w₀ : ℝ) (t w : G → ℝ) (c : ℝ) (F : Par A R G → Par A R G) :
    ¬ Model (fun x : Par A R G => c + ∑ s, ℓ s (MdlHier.pred X Z grp s x) +
      (∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + scales g₀ w₀ t w (ta x))) F := by
  refine log_scale (.inr (.inr g₀)) (q := fun _ => 0) (G := fun y => c + ∑ s, ℓ s (∑ a, X s a * mu y a +
    ∑ r, Z s r * ((if grp r = g₀ then ta y g₀ else exp (ta y (grp r))) * ze y r)) + (∑ a, (mu y a - m a) ^ 2 / (2 * v a) + ∑ r, ze y r ^ 2 / 2 +
      (ta y g₀ ^ 2 / (2 * w₀) + ∑ g ∈ univ.erase g₀, (ta y g - t g) ^ 2 / (2 * w g)))) ?_ (fun τ => hasFDerivAt_const _ _) (-1) (fun x => ?_) F
  · have h1 : ∀ r, ContDiff ℝ 1 fun y : Par A R G => if grp r = g₀ then ta y g₀ else exp (ta y (grp r)) := fun r => by
      by_cases hr : grp r = g₀
      · simp only [if_pos hr]; exact cta g₀
      · simp only [if_neg hr]; exact (cta (grp r)).exp
    have h2 : ∀ s, ContDiff ℝ 1 fun y : Par A R G => ∑ a, X s a * mu y a +
        ∑ r, Z s r * ((if grp r = g₀ then ta y g₀ else exp (ta y (grp r))) * ze y r) := fun s =>
      (ContDiff.sum fun a _ => contDiff_const.mul (cmu a)).add (ContDiff.sum fun r _ => contDiff_const.mul ((h1 r).mul (cze r)))
    have h3 : ContDiff ℝ 1 fun y : Par A R G => ∑ r, ze y r ^ 2 / 2 := ContDiff.sum fun r _ => ((cze r).pow 2).div_const _
    exact (contDiff_const.add (ContDiff.sum fun s _ => (hℓ s).comp (h2 s))).add (((cmus m v).add h3).add (ctas g₀ w₀ t w))
  · have h1 : ∀ r, (if grp r = g₀ then ta (toScale (.inr (.inr g₀)) x) g₀ else exp (ta (toScale (.inr (.inr g₀)) x) (grp r))) = exp (ta x (grp r)) :=
      fun r => by
        by_cases hr : grp r = g₀
        · rw [if_pos hr, ta_self, hr]
        · rw [if_neg hr, ta_ne hr]
    simp only [h1, mu_scale, ze_scale, scales_eq, MdlHier.pred]
    change _ = _ + -1 * ta x g₀
    ring

/-- **The centered hierarchical linear model with a half-normal prior on one scale is not a model in the coordinate `τ`**, for any vector field. -/
theorem centered (X : S → A → ℝ) (Z : S → R → ℝ) (y u : S → ℝ) (B : R → A → ℝ) (grp : R → G) (m v : A → ℝ) (g₀ : G) (w₀ : ℝ) (t w : G → ℝ) (c : ℝ)
    (F : Par A R G → Par A R G) : ¬ Model (fun x : Par A R G => c +
      ∑ r, ((ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)) +
      (∑ s, (MdlHierCentered.obs X Z s x - y s) ^ 2 / (2 * u s) + ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + scales g₀ w₀ t w (ta x))) F := by
  refine log_scale (.inr (.inr g₀)) (q := fun x => ∑ r, (ze x r - ∑ a, B r a * mu x a) ^ 2 * (exp (-2 * ta x (grp r)) / 2))
    (G := fun x => c + ∑ r, (if grp r = g₀ then 0 else ta x (grp r)) + (∑ s, (MdlHierCentered.obs X Z s x - y s) ^ 2 / (2 * u s) +
      ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + (ta x g₀ ^ 2 / (2 * w₀) + ∑ g ∈ univ.erase g₀, (ta x g - t g) ^ 2 / (2 * w g)))) ?_ (fun τ => ?_)
    ((#{r | grp r = g₀} : ℕ) - 1) (fun x => ?_) F
  · have h1 : ∀ r, ContDiff ℝ 1 fun y : Par A R G => if grp r = g₀ then 0 else ta y (grp r) := fun r => by
      by_cases hr : grp r = g₀
      · simp only [if_pos hr]; exact contDiff_const
      · simp only [if_neg hr]; exact cta (grp r)
    have h2 : ∀ s, ContDiff ℝ 1 fun y : Par A R G => MdlHierCentered.obs X Z s y := fun s =>
      (ContDiff.sum fun a _ => contDiff_const.mul (cmu a)).add (ContDiff.sum fun r _ => contDiff_const.mul (cze r))
    have h3 : ContDiff ℝ 1 fun x : Par A R G => ∑ s, (MdlHierCentered.obs X Z s x - y s) ^ 2 / (2 * u s) :=
      ContDiff.sum fun s _ => (((h2 s).sub contDiff_const).pow 2).div_const _
    exact (contDiff_const.add (ContDiff.sum fun r _ => h1 r)).add ((h3.add (cmus m v)).add (ctas g₀ w₀ t w))
  · have h1 : ∀ r : R, HasFDerivAt (fun x : Par A R G => (ze x r - ∑ a, B r a * mu x a) ^ 2 * (exp (-2 * ta x (grp r)) / 2))
        (0 : Par A R G →L[ℝ] ℝ) (EuclideanSpace.single (.inr (.inr g₀)) τ) := fun r => by
      have a1 : DifferentiableAt ℝ (fun x : Par A R G => ze x r - ∑ a, B r a * mu x a) (EuclideanSpace.single (.inr (.inr g₀)) τ) :=
        (((cze r).sub (ContDiff.sum fun a _ => contDiff_const.mul (cmu a))).differentiable (by simp)) _
      have a2 : DifferentiableAt ℝ (fun x : Par A R G => exp (-2 * ta x (grp r)) / 2) (EuclideanSpace.single (.inr (.inr g₀)) τ) :=
        (((contDiff_const.mul (cta (grp r))).exp.div_const _).differentiable (by simp)) _
      have a0 : ze (EuclideanSpace.single (.inr (.inr g₀)) τ : Par A R G) r - ∑ a, B r a * mu (EuclideanSpace.single (.inr (.inr g₀)) τ : Par A R G) a = 0 := by
        simp [ze, mu]
      refine ((a1.hasFDerivAt.pow 2).mul a2.hasFDerivAt).congr_fderiv ?_
      simp only [a0]
      simp
    have h2 := HasFDerivAt.fun_sum fun r (_ : r ∈ (univ : Finset R)) => h1 r
    rwa [sum_const_zero] at h2
  · have h1 : ∀ r, (if grp r = g₀ then 0 else ta (toScale (.inr (.inr g₀)) x) (grp r)) = ta x (grp r) - if grp r = g₀ then ta x g₀ else 0 :=
      fun r => by
        by_cases hr : grp r = g₀
        · rw [if_pos hr, if_pos hr, hr, sub_self]
        · rw [if_neg hr, if_neg hr, ta_ne hr, sub_zero]
    have h2 : ∑ r, (if grp r = g₀ then ta x g₀ else 0) = (#{r | grp r = g₀} : ℕ) * ta x g₀ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp only [h1, mu_scale, ze_scale, scales_eq, MdlHierCentered.obs, sum_add_distrib, sum_sub_distrib, h2, mul_div_assoc]
    change _ = _ + _ * ta x g₀
    ring

end hierarchical

end RTS.MdlHierLog
