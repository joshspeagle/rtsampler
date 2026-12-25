import RTS.Paper.Thermostat.Table

/-!
# Models with a descent field, for predictors with any number of values

Paper: `prop:s-models` in section `sec:s-models` of the online appendix of the mini-batch paper.

The proposition lists the posteriors to which the theorem on averages of second order applies. Datum `i` has the negative log-likelihood
`ψ i (η i x)`, where the predictor `η i x` has any number `q` of values. The normed space `H` stands for `ℝ^q` with the maximum norm, so
the norm of a derivative of `ψ i` is the sum of the absolute values of the partial derivatives.

* `Covers c ℓ R`: the property that the proposition states. For the constant `c`, the losses `ℓ i` of the data and the negative log prior
  `R` it says that `MdlNetRun.Post` holds in all coordinates `x` with `y j = q j * x j + b j` and `q j > 0`. `Covers.original` is the case
  of the original coordinates. `CoversNoise` is the same property for models with unknown noise levels.
* `linear_models`: part (i), generalized linear models.
* `network_models`: part (ii), networks with shared weights.
* `nonCentered_models`: part (iii), first form, with normal priors on the logarithms of the scales.
* `scaled_models`: part (iii), second form, with scales `λ` that have normal priors with mean zero.
* `centered_models`: part (iv), if the vectors `b i` span the space of the effects.
* `linear_noise_models`, `network_noise_models`, `nonCentered_noise_models`: part (v), unknown noise levels.
* `softmax_scaled`: an instance with several classes, which shows that the assumptions can hold.

The proof of the second form uses two blocks of coordinates, the scales `λ` and then `(μ, z)`. The predictor is linear in the last block,
and its derivative along the first block is the predictor without the term of `μ`.
-/

open MeasureTheory Finset Real Filter Topology WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.ModelsWithDescentField

open RTS.Paper.Thermostat MdlNetBase MdlNetPrior MdlNetScale MdlNetRun MdlRunGrow MdlHierField MdlNetPost

/-! ### The property that the proposition states -/

section coordinates

variable {ι J K : Type*} [Fintype ι] [Fintype J] [Fintype K]

/-- The original coordinates `y j = q j * x j + b j` as a function of the new coordinates `x`. -/
noncomputable def moved (q b : J → ℝ) (x : EuclideanSpace ℝ J) : EuclideanSpace ℝ J := toLp 2 fun j => q j * x j + b j

/-- **What the proposition says about a posterior** with the constant `c`, the losses `ℓ i` of the data and the negative log prior `R`. For
all scales `q j > 0` and all shifts `b j`, the loss in the coordinates `x` with `y j = q j * x j + b j` has a descent field and the growth
that `MdlNetRun.Post` describes. -/
def Covers (c : ℝ) (ℓ : ι → EuclideanSpace ℝ J → ℝ) (R : EuclideanSpace ℝ J → ℝ) : Prop :=
  ∀ q b : J → ℝ, (∀ j, 0 < q j) → ∃ F, Post F c (fun i x => ℓ i (moved q b x)) fun x => R (moved q b x)

/-- The same for models with unknown noise levels. The logarithms `z.snd` of the noise levels are rescaled and shifted as well. -/
def CoversNoise (c : ℝ) (ℓ : ι → WithNoise (EuclideanSpace ℝ J) K → ℝ) (R : WithNoise (EuclideanSpace ℝ J) K → ℝ) : Prop :=
  ∀ (q b : J → ℝ) (r d : K → ℝ), (∀ j, 0 < q j) → (∀ g, 0 < r g) →
    ∃ F, Post F c (fun i (z : WithNoise (EuclideanSpace ℝ J) K) => ℓ i (toLp 2 (moved q b z.fst, moved r d z.snd)))
      fun z => R (toLp 2 (moved q b z.fst, moved r d z.snd))

variable {c : ℝ} {ℓ : ι → EuclideanSpace ℝ J → ℝ} {R : EuclideanSpace ℝ J → ℝ}

theorem covers_of {F : EuclideanSpace ℝ J → EuclideanSpace ℝ J} (hF : Diag F) (P : Post F c ℓ R) : Covers c ℓ R :=
  fun _ b q0 => P.rescale hF q0 b

/-- The scales `q = 1` and the shifts `b = 0` give the original coordinates. -/
theorem Covers.original (h : Covers c ℓ R) : ∃ F, Post F c ℓ R := by
  obtain ⟨F, hF⟩ := h (fun _ => 1) (fun _ => 0) fun _ => one_pos
  have e : ∀ x : EuclideanSpace ℝ J, moved (fun _ => 1) (fun _ => 0) x = x := fun x => by ext j; simp [moved]
  simp only [e] at hF
  exact ⟨F, hF⟩

end coordinates

/-! ### Parts (i) and (ii): generalized linear models and networks -/

section layers

variable {ι P H : Type*} [Fintype ι] [Fintype P] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Part (i), generalized linear models.** The predictor `∑_j β_j X_j` has any number of values, and the losses grow at most
exponentially in it. The coefficients have independent normal priors. The field is `F = x`. -/
theorem linear_models (X : ι → P → H) {ψ : ι → H → ℝ} (hψ : ∀ i, LossClass (ψ i)) (eψ : ∀ i, Exponential (ψ i)) (m : P → ℝ) {v : P → ℝ}
    (v0 : ∀ j, 0 < v j) {c : ℝ} (c1 : 1 ≤ c) :
    Covers c (fun i (β : EuclideanSpace ℝ P) => ψ i (linear (X i) β)) fun β => normalPrior m v β := by
  obtain ⟨T, hT⟩ : ∃ T : ι → EuclideanSpace ℝ P →L[ℝ] H, ∀ i β, linear (X i) β = T i β :=
    ⟨fun i => ∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ P →L[ℝ] ℝ).smulRight (X i j), fun i β => by
      simp [linear, _root_.sum_apply]⟩
  simp only [hT]
  have L := fun i => (hψ i).toLoss
  obtain ⟨⟨ε, ε0, h⟩, sm⟩ := MdlNetData.model (l := 0) (lay := fun _ : P => 0) (η := fun i β => T i β) (fun _ => le_rfl) L
    (fun i => (T i).hasTemperateGrowth) (fun i x => by
      have b : blk (fun _ : P => 0) 0 x = x := by ext j; simp
      have e : ∀ t : ℝ, T i (x + t • blk (fun _ : P => 0) 0 x) = T i x + t • T i x := fun t => by rw [b, map_add, map_smul]
      simp only [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T i x)).const_add (T i x))
    (fun k hk => absurd hk (Nat.not_lt_zero k)) m v0 c1
  exact covers_of (diag_net (fun _ => le_rfl) (lt_min ε0 one_pos) (min_le_right ε 1))
    ⟨h _ (lt_min ε0 one_pos) (min_le_left ε 1), sm, Ge.of_temp (temp_nprior m v), fun i => (loss_ge (L i) (eψ i)).lin (T i),
      low_of m v0 c1 fun i β => (L i).nonneg _⟩

/-- **Part (ii), networks** with any number of hidden layers of any widths, also with weights that share a parameter. The output has any
number of values, and the losses grow at most polynomially in it. All parameters have independent normal priors. -/
theorem network_models {U : ℕ → Type*} [∀ k, Fintype (U k)] {l : ℕ} (N : Network P U l) {σ : ℝ → ℝ} (hσ : Activation σ) (a : ι → U 0 → ℝ)
    {ψ : ι → (U (l + 1) → ℝ) → ℝ} (hψ : ∀ i, LossClass (ψ i)) (pψ : ∀ i, Polynomial (ψ i)) (m : P → ℝ) {v : P → ℝ} (v0 : ∀ p, 0 < v p)
    {c : ℝ} (c1 : 1 ≤ c) : Covers c (fun i (θ : EuclideanSpace ℝ P) => ψ i (N.output σ θ (a i))) fun θ => normalPrior m v θ := by
  obtain ⟨κ, h⟩ := hσ.act
  obtain ⟨F, d, hF⟩ := MdlNetRun.shared N.arch_local (fun p => Nat.lt_succ_iff.mp (N.layer p).2) h a (fun i => (hψ i).toLoss) pψ m v0 c1
  simp only [N.output_eq]
  exact covers_of d hF

end layers

/-! ### Part (iii): hierarchical models in non-centered form -/

section hierarchical

variable {ι H A Q G : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype A] [Fintype Q] [Fintype G]
  (X : ι → A → H) (Z : ι → Q → H) (group : Q → G)

/-- **Part (iii), first form.** The predictor is `∑_a μ_a X_a + ∑_r e^{τ_{g(r)}} z_r Z_r`. The coefficients `μ` and the logarithms `τ` of
the scales have independent normal priors, and `z_r ~ N(0, 1)`. The field is `(μ, z, β clip(τ))` with `β = ε / (1 + |(μ, z)|)`. -/
theorem nonCentered_models {ψ : ι → H → ℝ} (hψ : ∀ i, LossClass (ψ i)) (pψ : ∀ i, Polynomial (ψ i)) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) {c : ℝ} (c1 : 1 ≤ c) :
    Covers c (fun i (x : Hierarchy A Q G) => ψ i (nonCentered (X i) (Z i) group x)) (nonCenteredPrior m v t w) := by
  have L := fun i => (hψ i).toLoss
  have V0 := var_pos (Q := Q) v0 w0
  have eR : nonCenteredPrior (Q := Q) m v t w = nprior (Sum.elim m (Sum.elim (fun _ => 0) t)) (Sum.elim v (Sum.elim (fun _ => 1) w)) :=
    prior_eq m v t w
  rw [eR]
  generalize (Sum.elim m (Sum.elim (fun _ => 0) t) : A ⊕ Q ⊕ G → ℝ) = M
  generalize (Sum.elim v (Sum.elim (fun _ => 1) w) : A ⊕ Q ⊕ G → ℝ) = V at V0 ⊢
  obtain ⟨η, hη⟩ : ∃ η : ι → Hierarchy A Q G → H, η = fun i => nonCentered (X i) (Z i) group := ⟨_, rfl⟩
  have eη : (fun i (x : Hierarchy A Q G) => ψ i (nonCentered (X i) (Z i) group x)) = fun i x => ψ i (η i x) := by rw [hη]
  rw [eη]
  obtain ⟨ρ, C, ρ0, C0, low, -⟩ := nprior_desc M V0
  have R0 := nprior_nonneg (m := M) V0
  have d0 : ∀ x, 0 ≤ ∑ i, ψ i (η i x) := fun x => sum_nonneg fun i _ => (L i).nonneg _
  have one : ∀ x, 1 ≤ c + ∑ i, ψ i (η i x) + nprior M V x := fun x => by linarith [d0 x, R0 x]
  have hV : ∀ x, 0 ≤ c + ∑ i, ψ i (η i x) + nprior M V x := fun x => zero_le_one.trans (one x)
  have low' : ∀ x, ρ * ‖x‖ ^ 2 ≤ c + ∑ i, ψ i (η i x) + nprior M V x + C := fun x => (low x).trans (by linarith [d0 x])
  have lin := fun T : Hierarchy A Q G →L[ℝ] ℝ => Sm.lin hV (Sl.of_sq hV ρ0 low') T
  -- the predictor and all its derivatives are slow
  have ps : ∀ i, Sm (fun x => c + ∑ i, ψ i (η i x) + nprior M V x) (η i) := fun i => by
    rw [show η i = nonCentered (X i) (Z i) group by rw [hη]]
    exact (Sm.sum univ hV fun a _ => Sm.clm hV (ContinuousLinearMap.toSpanSingleton ℝ (X i a)) (lin (EuclideanSpace.proj (.inl a)))).add
      (Sm.sum univ hV fun r _ => Sm.clm hV (ContinuousLinearMap.toSpanSingleton ℝ (Z i r)) (Sm.mul hV
        (by have h := exp_sm hV ρ0 low' 1 (.inr (.inr (group r))); simp only [one_mul] at h; exact h)
          (lin (EuclideanSpace.proj (.inr (.inl r))))))
  have dη : ∀ i, Differentiable ℝ (η i) := fun i => (ps i).1.differentiable (by simp)
  obtain ⟨terms, sL⟩ := post_sm L (by linarith) R0 ps
    (Sm.temp hV (temp_nprior M V) (Sm.lin hV (Sl.of_sq hV ρ0 low') (ContinuousLinearMap.id ℝ (Hierarchy A Q G))))
  obtain ⟨B, B0, hB⟩ := descent L dη c
  obtain ⟨D, D0, hD⟩ := nonCentered_err X Z group
  have ε0 : 0 < 1 / (1 + D) := by positivity
  have ε2 : 1 / (1 + D) * (1 + D) = 1 := by field_simp
  have ε3 : 0 ≤ 1 / (1 + D) * D := by positivity
  have ε1 : 1 / (1 + D) ≤ 1 := by nlinarith
  have growth : ∀ i, Ge (η i) := fun i => by
    rw [show η i = nonCentered (X i) (Z i) group by rw [hη]]
    have c1 : ∀ a, Ge fun x : Hierarchy A Q G => coefficient x a • X i a := fun a => Ge.of_temp
      ((ContinuousLinearMap.toSpanSingleton ℝ (X i a)).comp (EuclideanSpace.proj (.inl a) : Hierarchy A Q G →L[ℝ] ℝ)).hasTemperateGrowth
    have c2 : ∀ r, Ge fun x : Hierarchy A Q G => (exp (logScale x (group r)) * effect x r) • Z i r := fun r =>
      Ge.temp (ContinuousLinearMap.toSpanSingleton ℝ (Z i r)).hasTemperateGrowth
        ((Ge.exp (EuclideanSpace.proj (.inr (.inr (group r))) : Hierarchy A Q G →L[ℝ] ℝ)).mul
          (Ge.of_temp (EuclideanSpace.proj (.inr (.inl r)) : Hierarchy A Q G →L[ℝ] ℝ).hasTemperateGrowth))
    exact (Ge.sum univ fun a _ => c1 a).add (Ge.sum univ fun r _ => c2 r)
  refine covers_of (diag_hier ε0 ε1 zero_le_one) ⟨?_, terms, Ge.of_temp (temp_nprior M V),
    fun i => Ge.temp (MdlRunEx.Poly.temp (pψ i) (L i)) (growth i), low_of M V0 c1 fun i x => (L i).nonneg _⟩
  refine model_hier ε0 ε1 zero_le_one V0 (Φ := fun x => c + ∑ i, ψ i (η i x)) (D := 2 * B) sL one ρ0 low'
    ((Differentiable.fun_sum fun i _ => ((L i).smooth.differentiable (by simp)).comp (dη i)).const_add c) fun x => ?_
  choose d d1 d2 using fun i => hD i x (1 / (1 + D)) ε0
  have κ0 := fac_pos ε0 zero_le_one x
  have κ1 := fac_le ε0 ε1 zero_le_one x
  have h1 := hB x (hfld (1 / (1 + D)) 1 x) d (1 + 1 / (1 + D) / (1 + 1 * ‖eff x‖)) (1 / (1 + D) * D) (by linarith)
    (by rw [hη]; exact d1) (by rw [hη]; exact d2)
  have g0 : 0 ≤ ∑ i, ‖fderiv ℝ (ψ i) (η i x)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 := mul_nonneg (show 0 ≤ 1 + 1 / (1 + D) / (1 + 1 * ‖eff x‖) - 1 / (1 + D) * D by nlinarith) g0
  have h3 := mul_le_mul_of_nonneg_right κ1 B0
  linarith

/-- The scales `λ_g` of the second form. Their signs are free. -/
def scale (x : Hierarchy A Q G) (g : G) : ℝ := x (.inr (.inr g))

/-- **The predictor of the second form**, `∑_a μ_a X_a + ∑_r λ_{g(r)} z_r Z_r`. -/
noncomputable def scaled (X : A → H) (Z : Q → H) (group : Q → G) (x : Hierarchy A Q G) : H :=
  ∑ a, coefficient x a • X a + ∑ r, (scale x (group r) * effect x r) • Z r

/-- The prior of the second form: `μ_a ~ N(m_a, v_a)`, `z_r ~ N(0, 1)` and `λ_g ~ N(0, w_g)`. -/
noncomputable def scaledPrior (m v : A → ℝ) (w : G → ℝ) (x : Hierarchy A Q G) : ℝ :=
  normalPrior m v (coefficient x) + ∑ r, effect x r ^ 2 / 2 + normalPrior (fun _ => 0) w (scale x)

omit [Fintype ι] in
theorem scaled_line (i : ι) (x w : Hierarchy A Q G) : HasDerivAt (fun t : ℝ => scaled (X i) (Z i) group (x + t • w))
    (∑ a, coefficient w a • X i a + ∑ r, (scale w (group r) * effect x r + scale x (group r) * effect w r) • Z i r) 0 := by
  have h1 := HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset A)) => (coord_line x w (.inl a)).smul_const (X i a)
  have h2 := HasDerivAt.fun_sum fun r (_ : r ∈ (univ : Finset Q)) =>
    ((coord_line x w (.inr (.inr (group r)))).mul (coord_line x w (.inr (.inl r)))).smul_const (Z i r)
  refine (h1.add h2).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rfl

omit [Fintype ι] in
theorem scaled_temp (i : ι) : (scaled (X i) (Z i) group : Hierarchy A Q G → H).HasTemperateGrowth := by
  have h := temp_coord (J := A ⊕ Q ⊕ G)
  exact (Function.HasTemperateGrowth.sum fun a _ => (h (.inl a)).fun_smul (Function.HasTemperateGrowth.const (X i a))).fun_add
    (Function.HasTemperateGrowth.sum fun r _ => ((h (.inr (.inr (group r)))).fun_mul (h (.inr (.inl r)))).fun_smul
      (Function.HasTemperateGrowth.const (Z i r)))

/-- **Part (iii), second form.** The predictor is `∑_a μ_a X_a + ∑_r λ_{g(r)} z_r Z_r` and has any number of values. The coefficients `μ` have
independent normal priors, `z_r ~ N(0, 1)`, and the scales `λ_g` have independent normal priors with mean zero. The blocks are `x_0 = λ` and
`x_1 = (μ, z)`. The predictor is linear in `x_1`, and its derivative along `x_0` is the predictor minus `∑_a μ_a X_a`. -/
theorem scaled_models {ψ : ι → H → ℝ} (hψ : ∀ i, LossClass (ψ i)) (pψ : ∀ i, Polynomial (ψ i)) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) {w : G → ℝ} (w0 : ∀ g, 0 < w g) {c : ℝ} (c1 : 1 ≤ c) :
    Covers c (fun i (x : Hierarchy A Q G) => ψ i (scaled (X i) (Z i) group x)) (scaledPrior m v w) := by
  have L := fun i => (hψ i).toLoss
  have V0 := var_pos (Q := Q) v0 w0
  have eR : scaledPrior (Q := Q) m v w =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) fun _ => 0)) (Sum.elim v (Sum.elim (fun _ => 1) w)) := prior_eq m v (fun _ => 0) w
  -- the block `x_1 = (μ, z)`
  have last : ∀ i (x : Hierarchy A Q G), HasDerivAt (fun t : ℝ => scaled (X i) (Z i) group (x + t • blk lay 1 x))
      (scaled (X i) (Z i) group x) 0 := fun i x => by
    refine (scaled_line X Z group i x _).congr_deriv ?_
    simp [scaled, coefficient, scale, effect, lay]
  -- the block `x_0 = λ`
  have p0 : ∀ i, 0 ≤ ∑ a, ‖X i a‖ := fun i => sum_nonneg fun _ _ => norm_nonneg _
  have inner : ∀ k < 1, ∃ a D : ℝ, 0 ≤ a ∧ 0 ≤ D ∧ ∀ i (x : Hierarchy A Q G), ∃ d,
      HasDerivAt (fun t : ℝ => scaled (X i) (Z i) group (x + t • blk lay k x)) d 0 ∧
        ‖d - a • scaled (X i) (Z i) group x‖ ≤ D * ∏ j ∈ Ioc k 1, (1 + ‖blk lay j x‖) := fun k hk => by
    obtain rfl : k = 0 := by omega
    refine ⟨1, ∑ i, ∑ a, ‖X i a‖, zero_le_one, sum_nonneg fun i _ => p0 i, fun i x => ⟨_, scaled_line X Z group i x _, ?_⟩⟩
    have e1 : (∑ a, coefficient (blk lay 0 x) a • X i a + ∑ r, (scale (blk lay 0 x) (group r) * effect x r +
        scale x (group r) * effect (blk lay 0 x) r) • Z i r) - (1 : ℝ) • scaled (X i) (Z i) group x = -∑ a, coefficient x a • X i a := by
      simp [scaled, coefficient, scale, effect, lay]
    have b2 : ‖∑ a, coefficient x a • X i a‖ ≤ (∑ a, ‖X i a‖) * ‖eff x‖ := by
      rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (mu_le x a) (norm_nonneg _)
    rw [e1, norm_neg, show Ioc 0 1 = {1} from rfl, prod_singleton]
    refine b2.trans (mul_le_mul (single_le_sum (f := fun i => ∑ a, ‖X i a‖) (fun i _ => p0 i) (mem_univ i)) ?_ (norm_nonneg _)
      (sum_nonneg fun i _ => p0 i))
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨⟨ε, ε0, h⟩, sm⟩ := MdlNetData.model lay_le L (scaled_temp X Z group) last inner
    (Sum.elim m (Sum.elim (fun _ => 0) fun _ => 0)) V0 c1
  rw [eR]
  exact covers_of (diag_net lay_le (lt_min ε0 one_pos) (min_le_right ε 1))
    ⟨h _ (lt_min ε0 one_pos) (min_le_left ε 1), sm, Ge.of_temp (temp_nprior _ _),
      fun i => Ge.temp (MdlRunEx.Poly.temp (pψ i) (L i)) (Ge.of_temp (scaled_temp X Z group i)), low_of _ V0 c1 fun i x => (L i).nonneg _⟩

/-- **An instance with several classes.** In a softmax regression the coefficients and the standardized effects of the groups move the scores
of all classes, and the scales of the effects have normal priors with mean zero. The constant `c = 1` is large enough. -/
theorem softmax_scaled {κ : Type*} [Fintype κ] (X : ι → A → κ → ℝ) (Z : ι → Q → κ → ℝ) (label : ι → κ) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) {w : G → ℝ} (w0 : ∀ g, 0 < w g) :
    Covers 1 (fun i (x : Hierarchy A Q G) => log (∑ j, exp (scaled (X i) (Z i) group x j)) - scaled (X i) (Z i) group x (label i))
      (scaledPrior m v w) :=
  scaled_models X Z group (ψ := fun i t => log (∑ j, exp (t j)) - t (label i)) (fun i => (likelihoods.2.2.2.1 (label i)).1)
    (fun i => (likelihoods.2.2.2.1 (label i)).2) m v0 w0 le_rfl

end hierarchical

/-! ### Part (iv): hierarchical linear models in centered form -/

section centered

variable {ι A Q G : Type*} [Fintype ι] [Fintype A] [Fintype Q] [Fintype G]

omit [Fintype ι] in
/-- If the vectors `Z i` span the space of the effects, then only the zero vector is orthogonal to all of them. -/
theorem determined {Z : ι → Q → ℝ} (h : Submodule.span ℝ (Set.range Z) = ⊤) (b : Q → ℝ) (hb : ∀ i, ∑ r, Z i r * b r = 0) : b = 0 := by
  have e : (∑ r, (LinearMap.proj r : (Q → ℝ) →ₗ[ℝ] ℝ).smulRight (b r)) = 0 := LinearMap.ext_on_range h fun i => by
    simpa [LinearMap.sum_apply] using hb i
  have e2 : ∑ r, b r * b r = 0 := by simpa [LinearMap.sum_apply] using congrArg (fun f => f b) e
  funext r
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg (b r)).mp e2 r (mem_univ r))

/-- **Part (iv), hierarchical linear models in centered form.** The datum `y_i` is normal with the mean `∑_a X_{ia} μ_a + ∑_r Z_{ir} ϑ_r` and the
known variance `u_i`. Given `μ` and `τ` the effects are independent with `ϑ_r ~ N(∑_a D_{ra} μ_a, e^{2 τ_{g(r)}})`. The vectors `Z i` span
the space of the effects. The constant `c` has to be large. -/
theorem centered_models (X : ι → A → ℝ) (Z : ι → Q → ℝ) (span : Submodule.span ℝ (Set.range Z) = ⊤) (y : ι → ℝ) {u : ι → ℝ}
    (u0 : ∀ i, 0 < u i) (D : Q → A → ℝ) (group : Q → G) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ}
    (w0 : ∀ g, 0 < w g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Covers c
      (fun i (x : Hierarchy A Q G) => (∑ a, X i a * coefficient x a + ∑ r, Z i r * effect x r - y i) ^ 2 / (2 * u i))
      (centeredPrior D group m v t w) := by
  obtain ⟨c₀, h⟩ := MdlNetRun.centered X Z (determined span) y u0 D group m v0 t w0
  refine ⟨c₀, fun c hc => ?_⟩
  obtain ⟨F, d, hF⟩ := h c hc
  exact covers_of d hF

end centered

/-! ### Part (v): unknown noise levels -/

section noise

variable {ι P K : Type*} [Fintype ι] [Fintype P] [Fintype K] (level : ι → K) (y : ι → ℝ) {u : ι → ℝ} (u0 : ∀ i, 0 ≤ u i) (s : K → ℝ)
  {q : K → ℝ} (q0 : ∀ g, 0 < q g)
include u0 q0

/-- **Part (v), linear regression with unknown noise levels.** The datum `y_i` has the variance `u_i + e^{2 ν_{g(i)}}` with a known `u_i ≥ 0`, and the
logarithms `ν` of the noise levels have independent normal priors. The constant `c` has to be large. -/
theorem linear_noise_models (X : ι → P → ℝ) (m : P → ℝ) {v : P → ℝ} (v0 : ∀ j, 0 < v j) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → CoversNoise c
    (fun i (z : WithNoise (EuclideanSpace ℝ P) K) => noiseLoss (u i) (y i) (linear (X i) z.fst) (z.snd (level i)))
      fun z => normalPrior m v z.fst + normalPrior s q z.snd := by
  obtain ⟨F, d, c, hF⟩ := MdlNetRun.linear_noise X m v0 level y u0 s q0
  have e : ∀ i (β : EuclideanSpace ℝ P), linear (X i) β = ∑ j, X i j * β j := fun i β =>
    sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  simp only [e]
  refine ⟨c, fun c' hc q b r b' r0 r0' => ?_⟩
  exact (hF c' hc).rescale_noise d r0 r0' b b'

/-- **Part (v), networks with unknown noise levels.** The datum `y_i` is an observation of the output `o i` of the network. -/
theorem network_noise_models {U : ℕ → Type*} [∀ k, Fintype (U k)] {l : ℕ} (N : Network P U l) {σ : ℝ → ℝ} (hσ : Activation σ)
    (a : ι → U 0 → ℝ) (o : ι → U (l + 1)) (m : P → ℝ) {v : P → ℝ} (v0 : ∀ p, 0 < v p) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → CoversNoise c
    (fun i (z : WithNoise (EuclideanSpace ℝ P) K) => noiseLoss (u i) (y i) (N.output σ z.fst (a i) (o i)) (z.snd (level i)))
      fun z => normalPrior m v z.fst + normalPrior s q z.snd := by
  obtain ⟨κ, h⟩ := hσ.act
  obtain ⟨F, d, c, hF⟩ := MdlNetRun.shared_noise N.arch_local (fun p => Nat.lt_succ_iff.mp (N.layer p).2) h a o m v0 level y u0 s q0
  simp only [N.output_eq]
  refine ⟨c, fun c' hc q b r b' r0 r0' => ?_⟩
  exact (hF c' hc).rescale_noise d r0 r0' b b'

/-- **Part (v), the first form of the hierarchical models in part (iii) with unknown noise levels.** -/
theorem nonCentered_noise_models {A Q G : Type*} [Fintype A] [Fintype Q] [Fintype G] (X : ι → A → ℝ) (Z : ι → Q → ℝ) (group : Q → G)
    (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → CoversNoise c
    (fun i (z : WithNoise (Hierarchy A Q G) K) => noiseLoss (u i) (y i) (nonCentered (X i) (Z i) group z.fst) (z.snd (level i)))
      fun z => nonCenteredPrior m v t w z.fst + normalPrior s q z.snd := by
  obtain ⟨F, d, c, hF⟩ := MdlNetRun.hier_noise X Z group m v0 t w0 level y u0 s q0
  have e : ∀ i (x : Hierarchy A Q G), nonCentered (X i) (Z i) group x = MdlHier.pred X Z group i x := fun i x => by
    unfold nonCentered MdlHier.pred
    congr 1
    · exact sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_comm]; rfl
    · exact sum_congr rfl fun r _ => by rw [smul_eq_mul, mul_comm]; rfl
  simp only [e]
  refine ⟨c, fun c' hc q b r b' r0 r0' => ?_⟩
  exact (hF c' hc).rescale_noise d r0 r0' b b'

end noise

end RTS.ModelsWithDescentField
