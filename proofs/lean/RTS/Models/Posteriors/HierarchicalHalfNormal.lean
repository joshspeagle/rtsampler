import RTS.Models.Posteriors.HierarchicalField
import RTS.Models.Posteriors.LayeredPosteriors

/-!
# Hierarchical models with half-normal priors on the scales (paper: `prop:models`)

The effects are `λ (grp r) * z r` with a normal prior on the number `λ g`, whose sign is free. The posterior does not change if `λ g` and all `z r`
of the group `g` change their signs, and `|λ g|` has a half-normal prior. So this is the hierarchical model with half-normal priors on the
standard deviations of the effects. The predictor is linear in `(μ, z)` and linear in `λ`, hence the theorem for layered models applies
with two blocks: the scales, and then the effects.
* `model`: the potential of the posterior is a model.
* `schools`: the example of the eight schools with a half-normal prior on the scale.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlHierHalf

open MdlDefs MdlNetBase MdlNetBlock MdlNetLoss MdlNetPrior MdlHierField

variable {A R G S : Type*} [Fintype A] [Fintype R] [Fintype G] [Fintype S]

/-- The scales with a free sign. -/
def la (x : Par A R G) (g : G) : ℝ := x (.inr (.inr g))

/-- **The linear predictor** of the data point `s`. The effect number `r` is `λ (grp r) * z r`. -/
def pred (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) (x : Par A R G) : ℝ :=
  ∑ a, X s a * mu x a + ∑ r, Z s r * (la x (grp r) * ze x r)

/-- The predictor does not change if a scale and all effects of its group change their signs. -/
theorem pred_flip (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) (x y : Par A R G) (e : G → ℝ) (he : ∀ g, e g * e g = 1)
    (h1 : ∀ a, mu y a = mu x a) (h2 : ∀ r, ze y r = e (grp r) * ze x r) (h3 : ∀ g, la y g = e g * la x g) :
    pred X Z grp s y = pred X Z grp s x := by
  simp only [pred, h1, h2, h3]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  linear_combination (Z s r * la x (grp r) * ze x r) * he (grp r)

theorem pred_line (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) (x w : Par A R G) :
    HasDerivAt (fun t : ℝ => pred X Z grp s (x + t • w))
      (∑ a, X s a * mu w a + ∑ r, Z s r * (la w (grp r) * ze x r + la x (grp r) * ze w r)) 0 := by
  have h1 := HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset A)) => (coord_line x w (.inl a)).const_mul (X s a)
  have h2 := HasDerivAt.fun_sum fun r (_ : r ∈ (univ : Finset R)) =>
    ((coord_line x w (.inr (.inr (grp r)))).mul (coord_line x w (.inr (.inl r)))).const_mul (Z s r)
  refine (h1.add h2).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rfl

theorem pred_temp (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) : (pred X Z grp s).HasTemperateGrowth := by
  have h := temp_coord (J := A ⊕ R ⊕ G)
  exact (Function.HasTemperateGrowth.sum fun a _ => (Function.HasTemperateGrowth.const (X s a)).fun_mul (h (.inl a))).fun_add
    (Function.HasTemperateGrowth.sum fun r _ => (Function.HasTemperateGrowth.const (Z s r)).fun_mul
      ((h (.inr (.inr (grp r)))).fun_mul (h (.inr (.inl r)))))

/-- **Hierarchical models with half-normal priors on the scales are models.** The priors are `μ a ~ N(m a, v a)`, `z r ~ N(0, 1)` and
`λ g ~ N(0, w g)`, all independent. The field leaves the effects `(μ, z)` as they are and multiplies the scales `λ` by
`ε s₀ / ((s₀ + |λ|) (s₁ + |(μ, z)|))` with `s₀ = (1 + |x|²)^(1/2)` and `s₁ = s₀^(1/2)`. -/
theorem model (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) {w : G → ℝ} (w0 : ∀ g, 0 < w g) {c : ℝ} (c1 : 1 ≤ c) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → Model (fun x : Par A R G => c + ∑ s, ℓ s (pred X Z grp s x) +
      (∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, la x g ^ 2 / (2 * w g))) (fld (blk lay) 1 ε)) ∧
    ∀ s, Sm (fun x : Par A R G => c + ∑ s, ℓ s (pred X Z grp s x) +
      (∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, la x g ^ 2 / (2 * w g)))
        fun x => ℓ s (pred X Z grp s x) := by
  have V0 : ∀ j, 0 < (Sum.elim v (Sum.elim (fun _ => 1) w) : A ⊕ R ⊕ G → ℝ) j := by rintro (a | r | g); exacts [v0 a, one_pos, w0 g]
  have e : ∀ x : Par A R G, ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, la x g ^ 2 / (2 * w g) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) fun _ => 0)) (Sum.elim v (Sum.elim (fun _ => 1) w)) x := fun x => by
    rw [nprior_par]; simp only [sub_zero, mul_one]; rfl
  simp only [e]
  refine MdlNetData.model lay_le hℓ (pred_temp X Z grp) (fun s x => ?_) (fun k hk => ?_) _ V0 c1
  · refine (pred_line X Z grp s x _).congr_deriv ?_
    simp [pred, mu, la, ze, lay]
  · obtain rfl : k = 0 := by omega
    have p0 : ∀ s, 0 ≤ ∑ a, |X s a| := fun s => sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨1, ∑ s, ∑ a, |X s a|, zero_le_one, sum_nonneg fun s _ => p0 s, fun s x => ⟨_, pred_line X Z grp s x _, ?_⟩⟩
    have e1 : (∑ a, X s a * mu (blk lay 0 x) a + ∑ r, Z s r * (la (blk lay 0 x) (grp r) * ze x r + la x (grp r) * ze (blk lay 0 x) r)) -
        (1 : ℝ) • pred X Z grp s x = -∑ a, X s a * mu x a := by
      simp [pred, mu, la, ze, lay]
    have b2 : |∑ a, X s a * mu x a| ≤ (∑ a, |X s a|) * ‖eff x‖ := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (mu_le x a) (abs_nonneg _)
    rw [e1, norm_neg, norm_eq_abs, show Ioc 0 1 = {1} from rfl, prod_singleton]
    refine b2.trans (mul_le_mul (single_le_sum (f := fun s => ∑ a, |X s a|) (fun s _ => p0 s) (mem_univ s)) ?_ (norm_nonneg _)
      (sum_nonneg fun s _ => p0 s))
    exact le_add_of_nonneg_left zero_le_one

/-- **The eight schools with a half-normal prior on the scale**, with any number of schools. The school `j` has the effect `μ + λ z j` and an
observation `y j` with the standard deviation `sd j`. The priors are `μ ~ N(m, v)`, `z j ~ N(0, 1)` and `λ ~ N(0, w)`. -/
theorem schools {J : Type*} [Fintype J] (y sd : J → ℝ) (m : ℝ) {v : ℝ} (v0 : 0 < v) {w : ℝ} (w0 : 0 < w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → Model (fun x : Par Unit J Unit =>
      1 + ∑ j, (mu x () + la x () * ze x j - y j) ^ 2 / (2 * sd j ^ 2) +
        ((mu x () - m) ^ 2 / (2 * v) + ∑ j, ze x j ^ 2 / 2 + la x () ^ 2 / (2 * w))) (fld (blk lay) 1 ε) := by
  classical
  have h := (model (A := Unit) (G := Unit) (fun (_ : J) _ => 1) (fun j r => if j = r then 1 else 0) (fun _ => ())
    (fun j => normal (y j) (sd j)) (fun _ => m) (fun _ => v0) (fun _ => w0) le_rfl).1
  simpa [pred] using h

end RTS.MdlHierHalf
