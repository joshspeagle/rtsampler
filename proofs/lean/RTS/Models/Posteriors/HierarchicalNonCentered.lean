import RTS.Models.Posteriors.HierarchicalField
import RTS.Models.Posteriors.PosteriorPotentials

/-!
# Hierarchical models in non-centered form are models (paper: `prop:models`)

The data point `s` has the linear predictor `∑ a, X s a * μ a + ∑ r, Z s r * (exp (τ (grp r)) * z r)`. The effects `exp (τ) z` have normal
priors with an unknown standard deviation `exp (τ g)` for every group `g`. The losses are arbitrary functions of the class `Loss`, so the
observations may be normal, binary or counts, for example.
* `pred_err`: along the field the predictor changes by `1 + κ` times its value up to a small multiple of a constant.
* `model`: the potential of the posterior is a model.
* `logistic_groups`: logistic regression with coefficients that vary between groups.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlHier

open MdlDefs MdlNetBase MdlNetLoss MdlNetPrior MdlNetPost MdlHierField

variable {A R G S : Type*} [Fintype A] [Fintype R] [Fintype G] [Fintype S]

/-- **The linear predictor** of the data point `s`. The effect number `r` is `exp (τ (grp r)) * z r`. -/
noncomputable def pred (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) (x : Par A R G) : ℝ :=
  ∑ a, X s a * mu x a + ∑ r, Z s r * (exp (ta x (grp r)) * ze x r)

theorem clip_exp (t : ℝ) : |exp t * (clip t - 1)| ≤ 2 * exp 1 := by
  rcases le_total 1 t with h | h
  · have h1 : clip t = 1 := by unfold clip; rw [min_eq_left h, max_eq_right (by norm_num)]
    rw [h1, sub_self, mul_zero, abs_zero]; positivity
  · rw [abs_mul, abs_exp, mul_comm]
    have h1 : |clip t - 1| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith [abs_clip t])
    exact mul_le_mul h1 (exp_le_exp.2 h) (exp_pos _).le (by norm_num)

theorem pred_line (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) (x w : Par A R G) :
    HasDerivAt (fun t : ℝ => pred X Z grp s (x + t • w))
      (∑ a, X s a * mu w a + ∑ r, Z s r * (exp (ta x (grp r)) * ta w (grp r) * ze x r + exp (ta x (grp r)) * ze w r)) 0 := by
  have h1 := HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset A)) => (coord_line x w (.inl a)).const_mul (X s a)
  have h2 := HasDerivAt.fun_sum fun r (_ : r ∈ (univ : Finset R)) =>
    ((coord_line x w (.inr (.inr (grp r)))).exp.mul (coord_line x w (.inr (.inl r)))).const_mul (Z s r)
  refine (h1.add h2).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rfl

/-- **The predictor along the field.** Its derivative is `1 + ε / (1 + |(μ, z)|)` times the predictor, up to a multiple of `ε`. The reason is
that `exp (τ) (clip τ - 1)` is bounded. -/
theorem pred_err (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : S) (x : Par A R G) (ε : ℝ), 0 < ε →
    ∃ d, HasDerivAt (fun t : ℝ => pred X Z grp s (x + t • hfld ε 1 x)) d 0 ∧
      ‖d - (1 + ε / (1 + 1 * ‖eff x‖)) • pred X Z grp s x‖ ≤ ε * C := by
  have p0 : ∀ s, 0 ≤ ∑ a, |X s a| + ∑ r, |Z s r| * (2 * exp 1) := fun s => by positivity
  refine ⟨∑ s, (∑ a, |X s a| + ∑ r, |Z s r| * (2 * exp 1)), sum_nonneg fun s _ => p0 s, fun s x ε ε0 =>
    ⟨_, pred_line X Z grp s x (hfld ε 1 x), ?_⟩⟩
  set κ := ε / (1 + 1 * ‖eff x‖) with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ * ‖eff x‖ ≤ ε := by
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (eff x)]
  have e : (∑ a, X s a * mu (hfld ε 1 x) a + ∑ r, Z s r * (exp (ta x (grp r)) * ta (hfld ε 1 x) (grp r) * ze x r +
      exp (ta x (grp r)) * ze (hfld ε 1 x) r)) - (1 + κ) • pred X Z grp s x =
      κ * (∑ r, Z s r * ze x r * (exp (ta x (grp r)) * (clip (ta x (grp r)) - 1)) - ∑ a, X s a * mu x a) := by
    have e1 : ∀ g, ta (hfld ε 1 x) g = κ * clip (ta x g) := fun g => by
      change ε * clip (ta x g) / (1 + 1 * ‖eff x‖) = _
      rw [hκ]; ring
    have e2 : ∑ a, X s a * mu (hfld ε 1 x) a = ∑ a, X s a * mu x a := rfl
    have e3 : ∑ r, Z s r * (exp (ta x (grp r)) * ta (hfld ε 1 x) (grp r) * ze x r + exp (ta x (grp r)) * ze (hfld ε 1 x) r) =
        κ * ∑ r, Z s r * ze x r * (exp (ta x (grp r)) * (clip (ta x (grp r)) - 1)) +
          (1 + κ) * ∑ r, Z s r * (exp (ta x (grp r)) * ze x r) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [e1, show ze (hfld ε 1 x) r = ze x r from rfl]
      ring
    rw [e2, e3, pred, smul_eq_mul]
    ring
  rw [e, norm_eq_abs, abs_mul, abs_of_pos κ0]
  have b1 : |∑ r, Z s r * ze x r * (exp (ta x (grp r)) * (clip (ta x (grp r)) - 1))| ≤
      ‖eff x‖ * ∑ r, |Z s r| * (2 * exp 1) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_mul]
    calc |Z s r| * |ze x r| * |exp (ta x (grp r)) * (clip (ta x (grp r)) - 1)| ≤ |Z s r| * ‖eff x‖ * (2 * exp 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ze_le x r) (abs_nonneg _)) (clip_exp _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b2 : |∑ a, X s a * mu x a| ≤ ‖eff x‖ * ∑ a, |X s a| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mu_le x a) (abs_nonneg _)
  calc _ ≤ κ * (‖eff x‖ * (∑ a, |X s a| + ∑ r, |Z s r| * (2 * exp 1))) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) κ0.le
    _ = κ * ‖eff x‖ * (∑ a, |X s a| + ∑ r, |Z s r| * (2 * exp 1)) := by ring
    _ ≤ ε * (∑ a, |X s a| + ∑ r, |Z s r| * (2 * exp 1)) := mul_le_mul_of_nonneg_right κ1 (p0 s)
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (f := fun s => ∑ a, |X s a| + ∑ r, |Z s r| * (2 * exp 1))
        (fun s _ => p0 s) (mem_univ s)) ε0.le

/-- **Hierarchical models in non-centered form are models.** The data point `s` has the linear predictor `pred X Z grp s` and the loss
`ℓ s`. The priors are `μ a ~ N(m a, v a)`, `z r ~ N(0, 1)` and `τ g ~ N(t g, w g)`, all independent. The field is
`(μ, z, ε clip(τ) / (1 + |(μ, z)|))` with a small `ε`. The loss of every single data point is slow relative to the potential. -/
theorem model (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) {c : ℝ} (c1 : 1 ≤ c) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → Model (fun x : Par A R G => c + ∑ s, ℓ s (pred X Z grp s x) +
      (∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g))) (hfld ε 1)) ∧
    ∀ s, Sm (fun x : Par A R G => c + ∑ s, ℓ s (pred X Z grp s x) +
      (∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g)))
        fun x => ℓ s (pred X Z grp s x) := by
  have V0 : ∀ j, 0 < (Sum.elim v (Sum.elim (fun _ => 1) w) : A ⊕ R ⊕ G → ℝ) j := by rintro (a | r | g); exacts [v0 a, one_pos, w0 g]
  have e : ∀ x : Par A R G, ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) t)) (Sum.elim v (Sum.elim (fun _ => 1) w)) x := fun x => by
    rw [nprior_par]; simp only [sub_zero, mul_one]
  simp only [e]
  generalize (Sum.elim m (Sum.elim (fun _ => 0) t) : A ⊕ R ⊕ G → ℝ) = M
  generalize (Sum.elim v (Sum.elim (fun _ => 1) w) : A ⊕ R ⊕ G → ℝ) = V at V0 ⊢
  obtain ⟨ρ, C, ρ0, C0, low, -⟩ := nprior_desc M V0
  have R0 := nprior_nonneg (m := M) V0
  have d0 : ∀ x : Par A R G, 0 ≤ ∑ s, ℓ s (pred X Z grp s x) := fun x => sum_nonneg fun s _ => (hℓ s).nonneg _
  have one : ∀ x : Par A R G, 1 ≤ c + ∑ s, ℓ s (pred X Z grp s x) + nprior M V x := fun x => by linarith [d0 x, R0 x]
  have hV : ∀ x : Par A R G, 0 ≤ c + ∑ s, ℓ s (pred X Z grp s x) + nprior M V x := fun x => zero_le_one.trans (one x)
  have low' : ∀ x : Par A R G, ρ * ‖x‖ ^ 2 ≤ c + ∑ s, ℓ s (pred X Z grp s x) + nprior M V x + C := fun x =>
    (low x).trans (by linarith [d0 x])
  have lin := fun T : Par A R G →L[ℝ] ℝ => Sm.lin hV (Sl.of_sq hV ρ0 low') T
  have ps : ∀ s, Sm (fun x : Par A R G => c + ∑ s, ℓ s (pred X Z grp s x) + nprior M V x) (pred X Z grp s) := fun s =>
    (Sm.sum univ hV fun a _ => (Sm.const hV (X s a)).mul hV (lin (EuclideanSpace.proj (.inl a)))).add
      (Sm.sum univ hV fun r _ => (Sm.const hV (Z s r)).mul hV (Sm.mul hV
        (by have h := exp_sm hV ρ0 low' 1 (.inr (.inr (grp r))); simp only [one_mul] at h; exact h)
          (lin (EuclideanSpace.proj (.inr (.inl r))))))
  have dη : ∀ s, Differentiable ℝ (pred X Z grp s) := fun s => (ps s).1.differentiable (by simp)
  obtain ⟨terms, sL⟩ := post_sm hℓ (by linarith) R0 ps
    (Sm.temp hV (temp_nprior M V) (Sm.lin hV (Sl.of_sq hV ρ0 low') (ContinuousLinearMap.id ℝ (Par A R G))))
  refine ⟨?_, terms⟩
  obtain ⟨K, K0, hK⟩ := descent hℓ dη c
  obtain ⟨D, D0, hD⟩ := pred_err X Z grp
  refine ⟨1 / (1 + D), by positivity, fun ε ε0 ε1 => ?_⟩
  have ε2 : ε * (1 + D) ≤ 1 := (le_div_iff₀ (by positivity)).1 ε1
  have ε3 : 0 ≤ ε * D := by positivity
  refine model_hier ε0 (by linarith) zero_le_one V0 (Φ := fun x => c + ∑ s, ℓ s (pred X Z grp s x)) (D := 2 * K) sL one ρ0 low'
    ((Differentiable.fun_sum fun s _ => ((hℓ s).smooth.differentiable (by simp)).comp (dη s)).const_add c) fun x => ?_
  choose d d1 d2 using fun s => hD s x ε ε0
  have κ0 := fac_pos ε0 zero_le_one x
  have κ1 := fac_le ε0 (by linarith) zero_le_one x
  have h1 := hK x (hfld ε 1 x) d (1 + ε / (1 + 1 * ‖eff x‖)) (ε * D) (by linarith) d1 d2
  have g0 : 0 ≤ ∑ s, ‖fderiv ℝ (ℓ s) (pred X Z grp s x)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 := mul_nonneg (show 0 ≤ 1 + ε / (1 + 1 * ‖eff x‖) - ε * D by linarith) g0
  have h3 := mul_le_mul_of_nonneg_right κ1 K0
  linarith

/-- **Hierarchical logistic regression.** The data point `s` belongs to the group `g s`, and it has the covariates `a s k` and the label `y s`,
which is `1` or `-1`. The coefficient of the covariate `k` in the group `j` is `μ k + exp (τ k) * z (j, k)`. The priors are `μ k ~ N(0, 1)`,
`z (j, k) ~ N(0, 1)` and `τ k ~ N(t, w)`. -/
theorem logistic_groups {K J : Type*} [Fintype K] [Fintype J] (a : S → K → ℝ) (g : S → J) (y : S → ℝ) (t : ℝ) {w : ℝ} (w0 : 0 < w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → Model (fun x : Par K (J × K) K =>
      1 + ∑ s, log (1 + exp (-(y s * ∑ k, a s k * (mu x k + exp (ta x k) * ze x (g s, k))))) +
        (∑ k, mu x k ^ 2 / 2 + ∑ r, ze x r ^ 2 / 2 + ∑ k, (ta x k - t) ^ 2 / (2 * w))) (hfld ε 1) := by
  classical
  have h := (model a (fun s (r : J × K) => if r.1 = g s then a s r.2 else 0) Prod.snd (fun s => logistic (y s)) (fun _ => 0)
    (fun _ => one_pos) (fun _ => t) (fun _ => w0) le_rfl).1
  have e : ∀ (s : S) (x : Par K (J × K) K), pred a (fun s (r : J × K) => if r.1 = g s then a s r.2 else 0) Prod.snd s x =
      ∑ k, a s k * (mu x k + exp (ta x k) * ze x (g s, k)) := fun s x => by
    simp only [pred, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true, mul_add, sum_add_distrib]
  simpa only [e, sub_zero, mul_one] using h

end RTS.MdlHier
