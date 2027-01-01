import RTS.Paper.Thermostat.Posterior
import RTS.Models.Posteriors.PosteriorAlgorithm
import RTS.Models.ModelAlgorithm.AlgorithmModelExamples

/-!
# The models of Table 2 (`tab:models`, upper part)

The rows of the table that Theorem 4 covers, "with independent normal priors for all coefficients, weights and logarithms of scales":

| Model | Parameters | Conditions | Lean |
|---|---|---|---|
| Generalized linear models | coefficients | normal, Student, logistic, softmax or Poisson likelihood, or another smooth convex loss of at most exponential growth (Appendix B) | `linear` |
| Networks of any depth and width, also with weights shared within a layer | weights and biases | smooth activation such as tanh, sigmoid, softplus or swish, and normal, Student, logistic or softmax likelihood | `Network` |
| Hierarchical models, non-centered | coefficients, standardized effects, logarithms of the scales | same likelihoods as for networks | `nonCentered` |
| Hierarchical linear models, centered | coefficients, effects, logarithms of the scales | known noise levels, and data that determine every effect | `centeredPrior` |
| Unknown noise levels | logarithms of the noise levels in addition | normal likelihood with a linear, non-centered or network mean | `noiseLoss` |

**Where to look.** The file defines the likelihoods, the activation functions, the predictors and the priors. Theorem 4 for each row stands
in `Bias.lean`. `likelihoods` and `activations` show that the examples of the table belong to the two classes.

**Notation.** Observation `i` enters through a function `ψ i` of the output `t ∈ H` of the model. Here `H` is `ℝ` for one output, and
`Out → ℝ` for the outputs in a finite set `Out`, for example one for each class of a softmax regression. The space `Out → ℝ` has the maximum
norm, so the norm of the derivative `fderiv ℝ ψ t` is `∑_j |∂_j ψ(t)|`. The coordinates of the parameters are numbered by finite sets.
-/

open MeasureTheory Finset Real Filter Topology
open scoped RealInnerProductSpace ContDiff Nat

namespace RTS.Paper.Thermostat

/-! ### Likelihoods and activation functions -/

section Classes

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **The class of losses in the appendix `app:bias`.** The negative log likelihood `ψ(t) ≥ 0` of an observation is a smooth
function of the output `t` of the model. -/
structure LossClass (ψ : H → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  nonneg : ∀ t, 0 ≤ ψ t
  /-- `∑_j |∂_j ψ(t)| ≤ t · ∇ψ(t) + C` -/
  inward : ∃ C, ∀ t, ‖fderiv ℝ ψ t‖ ≤ fderiv ℝ ψ t t + C
  /-- All derivatives are bounded by polynomials in `|t|` and `ψ(t)`. -/
  derivatives : ∀ k : ℕ, ∃ (A : ℝ) (n : ℕ), ∀ t, ‖iteratedFDeriv ℝ k ψ t‖ ≤ A * (1 + ‖t‖ + ψ t) ^ n

/-- The loss grows at most polynomially. -/
def Polynomial (ψ : H → ℝ) : Prop := ∃ (C : ℝ) (n : ℕ), ∀ t, ψ t ≤ C * (1 + ‖t‖) ^ n

/-- The loss grows at most exponentially. -/
def Exponential (ψ : H → ℝ) : Prop := ∃ C k : ℝ, ∀ t, ψ t ≤ C * exp (k * ‖t‖)

/-- **The smooth activation functions of the table.** The derivatives of `σ` grow at most polynomially, the slope is bounded, and
`u σ'(u) - a σ(u)` is bounded for some `a ≥ 0`. -/
structure Activation (σ : ℝ → ℝ) : Prop where
  temperate : σ.HasTemperateGrowth
  slope : ∃ C, ∀ u, |deriv σ u| ≤ C
  homogeneous : ∃ a C : ℝ, 0 ≤ a ∧ ∀ u, |u * deriv σ u - a * σ u| ≤ C

end Classes

/-! ### Predictors -/

section Predictors

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {P A Q G : Type*} [Fintype P] [Fintype A] [Fintype Q] [Fintype G]

/-- **The predictor of a generalized linear model**, `∑_j β_j X_j` with the coefficients `β` and the covariates `X_j`. -/
def linear (X : P → H) (β : EuclideanSpace ℝ P) : H := ∑ j, β j • X j

/-- **A feed-forward network** with `l` hidden layers and the parameters `θ_p`. Layer `0` is the input, layer `l + 1` is the output, and
`U k` is the set of the units of layer `k`. The weight from the unit `j` of layer `k` to the unit `i` of layer `k + 1` is
`∑_p weight k i j p θ_p`, and the bias of the unit `i` is `∑_p bias k i p θ_p`. Every parameter belongs to one layer. A fully connected
network has one parameter for every weight and every bias (`fullyConnected`), and in a convolution many weights share a parameter. -/
structure Network (P : Type*) (U : ℕ → Type*) (l : ℕ) where
  /-- the layer of a parameter -/
  layer : P → Fin (l + 1)
  /-- the coefficients of the parameters in the weights -/
  weight : (k : ℕ) → U (k + 1) → U k → P → ℝ
  /-- the coefficients of the parameters in the biases -/
  bias : (k : ℕ) → U (k + 1) → P → ℝ
  /-- The weights and biases of a layer depend on the parameters of this layer alone. -/
  weight_own : ∀ k i j p, (layer p : ℕ) ≠ k → weight k i j p = 0
  bias_own : ∀ k i p, (layer p : ℕ) ≠ k → bias k i p = 0

variable {U : ℕ → Type*} [∀ k, Fintype (U k)] {l : ℕ}

/-- What the unit `i` of layer `k + 1` receives if the units of layer `k` have the values `z`. -/
def Network.input (N : Network P U l) (θ : EuclideanSpace ℝ P) (k : ℕ) (z : U k → ℝ) (i : U (k + 1)) : ℝ :=
  ∑ j, (∑ p, N.weight k i j p * θ p) * z j + ∑ p, N.bias k i p * θ p

/-- The values of the units of layer `k` for the input `a` and the activation function `σ`. -/
def Network.hidden (N : Network P U l) (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ P) (a : U 0 → ℝ) : (k : ℕ) → U k → ℝ
  | 0 => a
  | k + 1 => fun i => σ (N.input θ k (N.hidden σ θ a k) i)

/-- **The output of the network.** The last layer has no activation function. -/
def Network.output (N : Network P U l) (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ P) (a : U 0 → ℝ) : U (l + 1) → ℝ :=
  N.input θ l (N.hidden σ θ a l)

/-- **The parameters of a hierarchical model**: coefficients `μ_a`, effects numbered by `Q`, and logarithms `τ_g` of the scales. -/
abbrev Hierarchy (A Q G : Type*) := EuclideanSpace ℝ (A ⊕ Q ⊕ G)

/-- The coefficients `μ`. -/
def coefficient (x : Hierarchy A Q G) (a : A) : ℝ := x (.inl a)

/-- The effects. -/
def effect (x : Hierarchy A Q G) (r : Q) : ℝ := x (.inr (.inl r))

/-- The logarithms `τ` of the scales. -/
def logScale (x : Hierarchy A Q G) (g : G) : ℝ := x (.inr (.inr g))

/-- **The predictor of a hierarchical model in non-centered form**, `∑_a μ_a X_a + ∑_r e^{τ_{g(r)}} z_r Z_r`. The effect `r` belongs to the
group `g(r)`, and its standardized value is `z_r`. -/
noncomputable def nonCentered (X : A → H) (Z : Q → H) (group : Q → G) (x : Hierarchy A Q G) : H :=
  ∑ a, coefficient x a • X a + ∑ r, (exp (logScale x (group r)) * effect x r) • Z r

end Predictors

/-! ### Priors and the normal likelihood with an unknown noise level -/

section Priors

variable {P A Q G : Type*} [Fintype P] [Fintype A] [Fintype Q] [Fintype G]

/-- The negative log density of independent normal priors `x_j ~ N(m_j, v_j)`, up to a constant. -/
noncomputable def normalPrior (m v : P → ℝ) (x : P → ℝ) : ℝ := ∑ j, (x j - m j) ^ 2 / (2 * v j)

/-- The prior of a non-centered hierarchical model: `μ_a ~ N(m_a, v_a)`, `z_r ~ N(0, 1)` and `τ_g ~ N(t_g, w_g)`. -/
noncomputable def nonCenteredPrior (m v : A → ℝ) (t w : G → ℝ) (x : Hierarchy A Q G) : ℝ :=
  normalPrior m v (coefficient x) + ∑ r, effect x r ^ 2 / 2 + normalPrior t w (logScale x)

/-- The prior of a centered hierarchical model: `μ_a ~ N(m_a, v_a)`, `τ_g ~ N(t_g, w_g)`, and given `μ` and `τ` the effects are
independent with `ϑ_r ~ N(∑_a D_{ra} μ_a, e^{2 τ_{g(r)}})`. -/
noncomputable def centeredPrior (D : Q → A → ℝ) (group : Q → G) (m v : A → ℝ) (t w : G → ℝ) (x : Hierarchy A Q G) : ℝ :=
  ∑ r, ((effect x r - ∑ a, D r a * coefficient x a) ^ 2 * exp (-2 * logScale x (group r)) / 2 + logScale x (group r)) +
    normalPrior m v (coefficient x) + normalPrior t w (logScale x)

/-- **The negative log likelihood of an observation** `y ~ N(η, u + e^{2ν})` with the unknown logarithm `ν` of the noise level and a
known variance `u ≥ 0`, up to a constant. -/
noncomputable def noiseLoss (u y η ν : ℝ) : ℝ := (η - y) ^ 2 / (2 * (u + exp (2 * ν))) + log (u + exp (2 * ν)) / 2

/-- The parameters `z.fst` of the mean together with the logarithms `z.snd` of the noise levels. -/
abbrev WithNoise (E G : Type*) := WithLp 2 (E × EuclideanSpace ℝ G)

end Priors

/-! ### The examples of the table belong to the classes -/

section Examples

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem LossClass.toLoss {ψ : H → ℝ} (h : LossClass ψ) : MdlNetLoss.Loss ψ := ⟨h.smooth, h.nonneg, h.inward, h.derivatives⟩

theorem LossClass.of {ψ : H → ℝ} (h : MdlNetLoss.Loss ψ) : LossClass ψ := ⟨h.smooth, h.nonneg, h.inward, h.growth⟩

omit [NormedSpace ℝ H] in
theorem Polynomial.exponential {ψ : H → ℝ} (h : Polynomial ψ) : Exponential ψ := by
  obtain ⟨C, n, hC⟩ := h
  refine ⟨|C|, n, fun t => (hC t).trans ?_⟩
  have a : (1 + ‖t‖) ^ n ≤ exp (n * ‖t‖) := by
    rw [exp_natCast_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ‖t‖]) n
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left a (abs_nonneg C))

/-- **The likelihoods of the table**, up to constants: the normal likelihood with the standard deviation `s`, the Student likelihood with
`ν` degrees of freedom and the scale `s`, the logistic likelihood of a label `y = 1` or `y = -1`, the softmax likelihood of the class `y`,
and the Poisson likelihood of a count `n` with the mean `e^t`. The first four grow at most polynomially. -/
theorem likelihoods {Out : Type*} [Fintype Out] :
    (∀ y s : ℝ, LossClass (fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2)) ∧ Polynomial fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2)) ∧
    (∀ y ν s : ℝ, 0 < ν → LossClass (fun t : ℝ => (ν + 1) / 2 * log (1 + (t - y) ^ 2 / (ν * s ^ 2))) ∧
      Polynomial fun t : ℝ => (ν + 1) / 2 * log (1 + (t - y) ^ 2 / (ν * s ^ 2))) ∧
    (∀ y : ℝ, LossClass (fun t : ℝ => log (1 + exp (-(y * t)))) ∧ Polynomial fun t : ℝ => log (1 + exp (-(y * t)))) ∧
    (∀ y : Out, LossClass (fun t : Out → ℝ => log (∑ j, exp (t j)) - t y) ∧ Polynomial fun t : Out → ℝ => log (∑ j, exp (t j)) - t y) ∧
    ∀ n : ℕ, LossClass (fun t : ℝ => exp t - n * t + log n !) ∧ Exponential fun t : ℝ => exp t - n * t + log n ! := by
  obtain ⟨p1, p2, p3, p4⟩ := MdlRunEx.likelihoods (ι := Out)
  have s : ∀ y ν s : ℝ, (fun t : ℝ => (ν + 1) / 2 * log (1 + (t - y) ^ 2 / (ν * s ^ 2))) =
      fun t : ℝ => (ν + 1) / 2 * log (1 + 1 / (ν * s ^ 2) * (t - y) ^ 2) := fun y ν s => by
    funext t; rw [one_div, ← div_eq_inv_mul]
  refine ⟨fun y s => ⟨.of (MdlNetLoss.normal y s), p1 y s⟩, fun y ν r hν => ?_, fun y => ⟨.of (MdlNetLoss.logistic y), p2 y⟩,
    fun y => ⟨.of (MdlNetMore.softmax y), p3 y⟩, fun n => ⟨.of (MdlNetLoss.poisson n), MdlNetRun.poisson_exp n⟩⟩
  rw [s]
  exact ⟨.of (MdlNetMore.student y (by positivity) (by positivity)), p4 y _ _ (by positivity) (by positivity)⟩

/-- **Convex losses** belong to the class if they are smooth, nonnegative and have derivatives of the size that the class asks for. -/
theorem lossClass_of_convex [FiniteDimensional ℝ H] {ψ : H → ℝ} (smooth : ContDiff ℝ ∞ ψ) (nonneg : ∀ t, 0 ≤ ψ t)
    (convex : ConvexOn ℝ Set.univ ψ) (derivatives : ∀ k : ℕ, ∃ (A : ℝ) (n : ℕ), ∀ t, ‖iteratedFDeriv ℝ k ψ t‖ ≤ A * (1 + ‖t‖ + ψ t) ^ n) :
    LossClass ψ := .of (MdlNetLoss.Loss.of_convex smooth nonneg convex derivatives)

theorem Activation.of {σ : ℝ → ℝ} {κ : ℝ} (h : MdlNetAct.Act σ κ) : Activation σ :=
  ⟨h.temperate, h.slope, by obtain ⟨C, hC⟩ := h.homog; exact ⟨κ, C, h.nonneg, hC⟩⟩

theorem Activation.act {σ : ℝ → ℝ} (h : Activation σ) : ∃ κ, MdlNetAct.Act σ κ := by
  obtain ⟨κ, C, κ0, hC⟩ := h.homogeneous; exact ⟨κ, h.temperate, κ0, h.slope, C, hC⟩

/-- **The activation functions of the table**: tanh, the sigmoid `1 / (1 + e^{-u})`, softplus `log (1 + e^u)` and swish
`u / (1 + e^{-u})`. -/
theorem activations : Activation tanh ∧ Activation (fun u => 1 / (1 + exp (-u))) ∧ Activation (fun u => log (1 + exp u)) ∧
    Activation fun u => u / (1 + exp (-u)) := by
  refine ⟨.of MdlNetAct.act_tanh, ?_, .of MdlNetAct.act_softplus, ?_⟩
  · have e : (fun u : ℝ => 1 / (1 + exp (-u))) = sigmoid := by funext u; rw [sigmoid_def, one_div]
    rw [e]; exact .of MdlNetAct.act_sigmoid
  · have e : (fun u : ℝ => u / (1 + exp (-u))) = MdlNetAct.silu := by funext u; rw [MdlNetAct.silu, sigmoid_def, div_eq_mul_inv]
    rw [e]; exact .of MdlNetAct.act_silu

open Classical in
/-- **The fully connected network**: the parameter `(k, i, some j)` is the weight from the unit `j` of layer `k` to the unit `i` of layer
`k + 1`, and `(k, i, none)` is the bias of this unit. -/
noncomputable def fullyConnected (U : ℕ → Type*) (l : ℕ) : Network (Σ k : Fin (l + 1), U (k + 1) × Option (U k)) U l where
  layer p := p.1
  weight k i j p := if h : k < l + 1 then if p = ⟨⟨k, h⟩, i, some j⟩ then 1 else 0 else 0
  bias k i p := if h : k < l + 1 then if p = ⟨⟨k, h⟩, i, none⟩ then 1 else 0 else 0
  weight_own k i j p hp := by
    split_ifs with h e
    · exact absurd (by rw [e]) hp
    all_goals rfl
  bias_own k i p hp := by
    split_ifs with h e
    · exact absurd (by rw [e]) hp
    all_goals rfl

/-- In the fully connected network every weight and every bias is a parameter of its own. -/
theorem fullyConnected_input {U : ℕ → Type*} [∀ k, Fintype (U k)] {l : ℕ}
    (θ : EuclideanSpace ℝ (Σ k : Fin (l + 1), U (k + 1) × Option (U k))) (k : Fin (l + 1)) (z : U k → ℝ) (i : U (k + 1)) :
    (fullyConnected U l).input θ k z i = ∑ j, θ ⟨k, i, some j⟩ * z j + θ ⟨k, i, none⟩ := by
  simp [Network.input, fullyConnected, Nat.le_of_lt_succ k.2]

end Examples

/-! ### The archive covers these models -/

section Bridge

open MdlNetBase MdlNetPrior MdlRunGrow

variable {ι : Type*} [Fintype ι]

/-- **What the proof of Theorem 4 needs from a posterior** with the negative log likelihoods `ℓ i` and the negative log prior `R`. The archive
calls it `Post`: there is a vector field along which the loss decreases fast enough, the loss grows at least quadratically, and the
derivatives of all terms grow at most exponentially. No statement of the paper refers to it. -/
def Covered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ℓ : ι → E → ℝ) (R : E → ℝ) : Prop :=
  ∃ (F : E → E) (c : ℝ), MdlNetRun.Post F c ℓ R

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {P A Q G K : Type*} [Fintype P] [Fintype A] [Fintype Q] [Fintype G]
  [Fintype K]

/-- Generalized linear models. -/
theorem covered_linear (X : ι → P → H) {ψ : ι → H → ℝ} (hψ : ∀ i, LossClass (ψ i)) (eψ : ∀ i, Exponential (ψ i)) (m : P → ℝ)
    {v : P → ℝ} (v0 : ∀ j, 0 < v j) :
    Covered (fun i (β : EuclideanSpace ℝ P) => ψ i (linear (X i) β)) fun β => normalPrior m v β := by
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
    (fun k hk => absurd hk (Nat.not_lt_zero k)) m v0 (c := 1) le_rfl
  exact ⟨_, 1, h ε ε0 le_rfl, sm, Ge.of_temp (temp_nprior m v), fun i => (MdlNetRun.loss_ge (L i) (eψ i)).lin (T i),
    MdlNetRun.low_of m v0 le_rfl fun i β => (L i).nonneg _⟩

section networks

variable {U : ℕ → Type*} [∀ k, Fintype (U k)] {l : ℕ}

/-- The network in the form of the archive. -/
noncomputable def Network.arch (N : Network P U l) : MdlNetLayer.Arch (EuclideanSpace ℝ P) U where
  wt k i j := ∑ p, N.weight k i j p • (EuclideanSpace.proj p : EuclideanSpace ℝ P →L[ℝ] ℝ)
  bias k i := ∑ p, N.bias k i p • (EuclideanSpace.proj p : EuclideanSpace ℝ P →L[ℝ] ℝ)

omit [∀ k, Fintype (U k)] in
theorem Network.arch_wt (N : Network P U l) (k : ℕ) (i : U (k + 1)) (j : U k) (θ : EuclideanSpace ℝ P) :
    N.arch.wt k i j θ = ∑ p, N.weight k i j p * θ p := by simp [Network.arch, _root_.sum_apply]

omit [∀ k, Fintype (U k)] in
theorem Network.arch_bias (N : Network P U l) (k : ℕ) (i : U (k + 1)) (θ : EuclideanSpace ℝ P) :
    N.arch.bias k i θ = ∑ p, N.bias k i p * θ p := by simp [Network.arch, _root_.sum_apply]

theorem Network.input_eq (N : Network P U l) (θ : EuclideanSpace ℝ P) (k : ℕ) (z : U k → ℝ) : N.input θ k z = N.arch.pre θ k z := by
  funext i; simp only [Network.input, MdlNetLayer.Arch.pre, N.arch_wt, N.arch_bias]

theorem Network.hidden_eq (N : Network P U l) (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ P) (a : U 0 → ℝ) (k : ℕ) :
    N.hidden σ θ a k = N.arch.layer σ θ a k := by
  induction k with
  | zero => rfl
  | succ k ih => funext i; rw [Network.hidden, MdlNetLayer.Arch.layer, ih, N.input_eq]

theorem Network.output_eq (N : Network P U l) (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ P) (a : U 0 → ℝ) :
    N.output σ θ a = N.arch.out σ l θ a := by rw [Network.output, N.input_eq, N.hidden_eq]; rfl

omit [∀ k, Fintype (U k)] in
theorem Network.arch_local (N : Network P U l) : N.arch.Local (blk fun p => (N.layer p : ℕ)) l := fun k _ m _ θ => by
  constructor
  · intro i j
    rw [N.arch_wt, N.arch_wt]
    by_cases h : m = k
    · rw [ite_eq_left h]
      refine sum_congr rfl fun p _ => ?_
      by_cases q : (N.layer p : ℕ) = m
      · rw [blk_apply, ite_eq_left q]
      · rw [N.weight_own k i j p (by rwa [← h]), zero_mul, zero_mul]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun p _ => ?_
      by_cases q : (N.layer p : ℕ) = m
      · rw [N.weight_own k i j p (by rwa [q]), zero_mul]
      · rw [blk_apply, ite_eq_right q, mul_zero]
  · intro i
    rw [N.arch_bias, N.arch_bias]
    by_cases h : m = k
    · rw [ite_eq_left h]
      refine sum_congr rfl fun p _ => ?_
      by_cases q : (N.layer p : ℕ) = m
      · rw [blk_apply, ite_eq_left q]
      · rw [N.bias_own k i p (by rwa [← h]), zero_mul, zero_mul]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun p _ => ?_
      by_cases q : (N.layer p : ℕ) = m
      · rw [N.bias_own k i p (by rwa [q]), zero_mul]
      · rw [blk_apply, ite_eq_right q, mul_zero]

/-- Networks. -/
theorem covered_network (N : Network P U l) {σ : ℝ → ℝ} (hσ : Activation σ) (a : ι → U 0 → ℝ) {ψ : ι → (U (l + 1) → ℝ) → ℝ}
    (hψ : ∀ i, LossClass (ψ i)) (pψ : ∀ i, Polynomial (ψ i)) (m : P → ℝ) {v : P → ℝ} (v0 : ∀ p, 0 < v p) :
    Covered (fun i (θ : EuclideanSpace ℝ P) => ψ i (N.output σ θ (a i))) fun θ => normalPrior m v θ := by
  obtain ⟨κ, h⟩ := hσ.act
  obtain ⟨F, -, hF⟩ := MdlNetRun.shared N.arch_local (fun p => Nat.lt_succ_iff.mp (N.layer p).2) h a (fun i => (hψ i).toLoss) pψ m v0
    (c := 1) le_rfl
  simp only [N.output_eq]
  exact ⟨F, 1, hF⟩

/-- Networks with unknown noise levels. The observation `i` belongs to the output `o i`. -/
theorem covered_network_noise (N : Network P U l) {σ : ℝ → ℝ} (hσ : Activation σ) (a : ι → U 0 → ℝ) (o : ι → U (l + 1)) (m : P → ℝ)
    {v : P → ℝ} (v0 : ∀ p, 0 < v p) (level : ι → K) (y : ι → ℝ) {u : ι → ℝ} (u0 : ∀ i, 0 ≤ u i) (s : K → ℝ) {q : K → ℝ}
    (q0 : ∀ g, 0 < q g) :
    Covered (fun i (z : WithNoise (EuclideanSpace ℝ P) K) => noiseLoss (u i) (y i) (N.output σ z.fst (a i) (o i)) (z.snd (level i)))
      fun z => normalPrior m v z.fst + normalPrior s q z.snd := by
  obtain ⟨κ, h⟩ := hσ.act
  obtain ⟨F, -, c, hF⟩ := MdlNetRun.shared_noise N.arch_local (fun p => Nat.lt_succ_iff.mp (N.layer p).2) h a o m v0 level y u0 s q0
  simp only [N.output_eq]
  exact ⟨_, c, hF c le_rfl⟩

end networks

/-- Linear models with unknown noise levels. -/
theorem covered_linear_noise (X : ι → P → ℝ) (m : P → ℝ) {v : P → ℝ} (v0 : ∀ j, 0 < v j) (level : ι → K) (y : ι → ℝ) {u : ι → ℝ}
    (u0 : ∀ i, 0 ≤ u i) (s : K → ℝ) {q : K → ℝ} (q0 : ∀ g, 0 < q g) :
    Covered (fun i (z : WithNoise (EuclideanSpace ℝ P) K) => noiseLoss (u i) (y i) (linear (X i) z.fst) (z.snd (level i)))
      fun z => normalPrior m v z.fst + normalPrior s q z.snd := by
  obtain ⟨F, -, c, hF⟩ := MdlNetRun.linear_noise X m v0 level y u0 s q0
  have e : ∀ i (β : EuclideanSpace ℝ P), linear (X i) β = ∑ j, X i j * β j := fun i β =>
    sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  simp only [e]
  exact ⟨_, c, hF c le_rfl⟩

/-- Non-centered hierarchical models with unknown noise levels. -/
theorem covered_nonCentered_noise (X : ι → A → ℝ) (Z : ι → Q → ℝ) (group : Q → G) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a)
    (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) (level : ι → K) (y : ι → ℝ) {u : ι → ℝ} (u0 : ∀ i, 0 ≤ u i) (s : K → ℝ) {q : K → ℝ}
    (q0 : ∀ g, 0 < q g) :
    Covered (fun i (z : WithNoise (Hierarchy A Q G) K) =>
        noiseLoss (u i) (y i) (nonCentered (X i) (Z i) group z.fst) (z.snd (level i)))
      fun z => nonCenteredPrior m v t w z.fst + normalPrior s q z.snd := by
  obtain ⟨F, -, c, hF⟩ := MdlNetRun.hier_noise X Z group m v0 t w0 level y u0 s q0
  have e : ∀ i (x : Hierarchy A Q G), nonCentered (X i) (Z i) group x = MdlHier.pred X Z group i x := fun i x => by
    unfold nonCentered MdlHier.pred
    congr 1
    · exact sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_comm]; rfl
    · exact sum_congr rfl fun r _ => by rw [smul_eq_mul, mul_comm]; rfl
  simp only [e]
  exact ⟨_, c, hF c le_rfl⟩

/-- Centered hierarchical linear models. -/
theorem covered_centered (X : ι → A → ℝ) (Z : ι → Q → ℝ) (inform : ∀ b : Q → ℝ, (∀ i, ∑ r, Z i r * b r = 0) → b = 0) (y : ι → ℝ)
    {u : ι → ℝ} (u0 : ∀ i, 0 < u i) (D : Q → A → ℝ) (group : Q → G) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ)
    {w : G → ℝ} (w0 : ∀ g, 0 < w g) :
    Covered (fun i (x : Hierarchy A Q G) =>
        (∑ a, X i a * coefficient x a + ∑ r, Z i r * effect x r - y i) ^ 2 / (2 * u i))
      (centeredPrior D group m v t w) := by
  obtain ⟨c, hc⟩ := MdlNetRun.centered X Z inform y u0 D group m v0 t w0
  obtain ⟨F, -, hF⟩ := hc c le_rfl
  exact ⟨F, c, hF⟩

/-! #### Non-centered hierarchical models with several predictors

The archive has one predictor for each observation. The softmax likelihood needs several, and the proof is the same. -/

section several

open MdlHierField MdlNetPost

variable (X : ι → A → H) (Z : ι → Q → H) (group : Q → G)

omit [Fintype ι] in
theorem nonCentered_line (i : ι) (x w : Hierarchy A Q G) :
    HasDerivAt (fun t : ℝ => nonCentered (X i) (Z i) group (x + t • w))
      (∑ a, coefficient w a • X i a + ∑ r, (exp (logScale x (group r)) * logScale w (group r) * effect x r +
        exp (logScale x (group r)) * effect w r) • Z i r) 0 := by
  have h1 := HasDerivAt.fun_sum fun a (_ : a ∈ (univ : Finset A)) => (coord_line x w (.inl a)).smul_const (X i a)
  have h2 := HasDerivAt.fun_sum fun r (_ : r ∈ (univ : Finset Q)) =>
    ((coord_line x w (.inr (.inr (group r)))).exp.mul (coord_line x w (.inr (.inl r)))).smul_const (Z i r)
  refine (h1.add h2).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rfl

/-- The predictor along the field of the archive. -/
theorem nonCentered_err : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (x : Hierarchy A Q G) (ε : ℝ), 0 < ε →
    ∃ d, HasDerivAt (fun t : ℝ => nonCentered (X i) (Z i) group (x + t • hfld ε 1 x)) d 0 ∧
      ‖d - (1 + ε / (1 + 1 * ‖eff x‖)) • nonCentered (X i) (Z i) group x‖ ≤ ε * C := by
  have p0 : ∀ i, 0 ≤ ∑ a, ‖X i a‖ + ∑ r, ‖Z i r‖ * (2 * exp 1) := fun i => by positivity
  refine ⟨∑ i, (∑ a, ‖X i a‖ + ∑ r, ‖Z i r‖ * (2 * exp 1)), sum_nonneg fun i _ => p0 i, fun i x ε ε0 =>
    ⟨_, nonCentered_line X Z group i x (hfld ε 1 x), ?_⟩⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ε / (1 + 1 * ‖eff x‖) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ * ‖eff x‖ ≤ ε := by
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (eff x)]
  have e1 : ∀ g, logScale (hfld ε 1 x) g = κ * clip (logScale x g) := fun g => by
    change ε * clip (logScale x g) / (1 + 1 * ‖eff x‖) = _
    rw [hκ]; ring
  have e : (∑ a, coefficient (hfld ε 1 x) a • X i a + ∑ r, (exp (logScale x (group r)) * logScale (hfld ε 1 x) (group r) * effect x r +
      exp (logScale x (group r)) * effect (hfld ε 1 x) r) • Z i r) - (1 + κ) • nonCentered (X i) (Z i) group x =
      κ • (∑ r, (effect x r * (exp (logScale x (group r)) * (clip (logScale x (group r)) - 1))) • Z i r -
        ∑ a, coefficient x a • X i a) := by
    have e3 : ∑ r, (exp (logScale x (group r)) * logScale (hfld ε 1 x) (group r) * effect x r +
        exp (logScale x (group r)) * effect (hfld ε 1 x) r) • Z i r =
        κ • ∑ r, (effect x r * (exp (logScale x (group r)) * (clip (logScale x (group r)) - 1))) • Z i r +
          (1 + κ) • ∑ r, (exp (logScale x (group r)) * effect x r) • Z i r := by
      rw [smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [e1, show effect (hfld ε 1 x) r = effect x r from rfl, smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    rw [show ∑ a, coefficient (hfld ε 1 x) a • X i a = ∑ a, coefficient x a • X i a from rfl, e3, nonCentered]
    module
  rw [← hκ, e, norm_smul, Real.norm_eq_abs, abs_of_pos κ0]
  have b1 : ‖∑ r, (effect x r * (exp (logScale x (group r)) * (clip (logScale x (group r)) - 1))) • Z i r‖ ≤
      ‖eff x‖ * ∑ r, ‖Z i r‖ * (2 * exp 1) := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |effect x r| * |exp (logScale x (group r)) * (clip (logScale x (group r)) - 1)| * ‖Z i r‖ ≤
          ‖eff x‖ * (2 * exp 1) * ‖Z i r‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (ze_le x r) (MdlHier.clip_exp _) (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have b2 : ‖∑ a, coefficient x a • X i a‖ ≤ ‖eff x‖ * ∑ a, ‖X i a‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mu_le x a) (norm_nonneg _)
  calc _ ≤ κ * (‖eff x‖ * (∑ a, ‖X i a‖ + ∑ r, ‖Z i r‖ * (2 * exp 1))) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) κ0.le
    _ = κ * ‖eff x‖ * (∑ a, ‖X i a‖ + ∑ r, ‖Z i r‖ * (2 * exp 1)) := by ring
    _ ≤ ε * (∑ a, ‖X i a‖ + ∑ r, ‖Z i r‖ * (2 * exp 1)) := mul_le_mul_of_nonneg_right κ1 (p0 i)
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ∑ a, ‖X i a‖ + ∑ r, ‖Z i r‖ * (2 * exp 1))
        (fun i _ => p0 i) (mem_univ i)) ε0.le

/-- Non-centered hierarchical models. -/
theorem covered_nonCentered {ψ : ι → H → ℝ} (hψ : ∀ i, LossClass (ψ i)) (pψ : ∀ i, Polynomial (ψ i)) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) :
    Covered (fun i (x : Hierarchy A Q G) => ψ i (nonCentered (X i) (Z i) group x)) (nonCenteredPrior m v t w) := by
  have L := fun i => (hψ i).toLoss
  have V0 := MdlNetRun.var_pos (Q := Q) v0 w0
  have eR : nonCenteredPrior (Q := Q) m v t w = nprior (Sum.elim m (Sum.elim (fun _ => 0) t)) (Sum.elim v (Sum.elim (fun _ => 1) w)) :=
    MdlNetRun.prior_eq m v t w
  rw [eR]
  generalize (Sum.elim m (Sum.elim (fun _ => 0) t) : A ⊕ Q ⊕ G → ℝ) = M
  generalize (Sum.elim v (Sum.elim (fun _ => 1) w) : A ⊕ Q ⊕ G → ℝ) = V at V0 ⊢
  obtain ⟨η, hη⟩ : ∃ η : ι → Hierarchy A Q G → H, η = fun i => nonCentered (X i) (Z i) group := ⟨_, rfl⟩
  have eη : (fun i (x : Hierarchy A Q G) => ψ i (nonCentered (X i) (Z i) group x)) = fun i x => ψ i (η i x) := by rw [hη]
  rw [eη]
  obtain ⟨ρ, C, ρ0, C0, low, -⟩ := nprior_desc M V0
  have R0 := nprior_nonneg (m := M) V0
  have d0 : ∀ x, 0 ≤ ∑ i, ψ i (η i x) := fun x => sum_nonneg fun i _ => (L i).nonneg _
  have one : ∀ x, 1 ≤ 1 + ∑ i, ψ i (η i x) + nprior M V x := fun x => by linarith [d0 x, R0 x]
  have hV : ∀ x, 0 ≤ 1 + ∑ i, ψ i (η i x) + nprior M V x := fun x => zero_le_one.trans (one x)
  have low' : ∀ x, ρ * ‖x‖ ^ 2 ≤ 1 + ∑ i, ψ i (η i x) + nprior M V x + C := fun x => (low x).trans (by linarith [d0 x])
  have lin := fun T : Hierarchy A Q G →L[ℝ] ℝ => Sm.lin hV (Sl.of_sq hV ρ0 low') T
  -- the predictor and all its derivatives grow slowly relative to the loss
  have ps : ∀ i, Sm (fun x => 1 + ∑ i, ψ i (η i x) + nprior M V x) (η i) := fun i => by
    rw [show η i = nonCentered (X i) (Z i) group by rw [hη]]
    exact (Sm.sum univ hV fun a _ => Sm.clm hV (ContinuousLinearMap.toSpanSingleton ℝ (X i a)) (lin (EuclideanSpace.proj (.inl a)))).add
      (Sm.sum univ hV fun r _ => Sm.clm hV (ContinuousLinearMap.toSpanSingleton ℝ (Z i r)) (Sm.mul hV
        (by have h := exp_sm hV ρ0 low' 1 (.inr (.inr (group r))); simp only [one_mul] at h; exact h)
          (lin (EuclideanSpace.proj (.inr (.inl r))))))
  have dη : ∀ i, Differentiable ℝ (η i) := fun i => (ps i).1.differentiable (by simp)
  obtain ⟨terms, sL⟩ := post_sm L (by norm_num) R0 ps
    (Sm.temp hV (temp_nprior M V) (Sm.lin hV (Sl.of_sq hV ρ0 low') (ContinuousLinearMap.id ℝ (Hierarchy A Q G))))
  obtain ⟨B, B0, hB⟩ := descent L dη 1
  obtain ⟨D, D0, hD⟩ := nonCentered_err X Z group
  have ε0 : 0 < 1 / (1 + D) := by positivity
  have ε2 : 1 / (1 + D) * (1 + D) = 1 := by field_simp
  have ε3 : 0 ≤ 1 / (1 + D) * D := by positivity
  have growth : ∀ i, Ge (η i) := fun i => by
    rw [show η i = nonCentered (X i) (Z i) group by rw [hη]]
    have c1 : ∀ a, Ge fun x : Hierarchy A Q G => coefficient x a • X i a := fun a =>
      Ge.of_temp ((ContinuousLinearMap.toSpanSingleton ℝ (X i a)).comp (EuclideanSpace.proj (.inl a) : Hierarchy A Q G →L[ℝ] ℝ)).hasTemperateGrowth
    have c2 : ∀ r, Ge fun x : Hierarchy A Q G => (exp (logScale x (group r)) * effect x r) • Z i r := fun r =>
      Ge.temp (ContinuousLinearMap.toSpanSingleton ℝ (Z i r)).hasTemperateGrowth
        ((Ge.exp (EuclideanSpace.proj (.inr (.inr (group r))) : Hierarchy A Q G →L[ℝ] ℝ)).mul
          (Ge.of_temp (EuclideanSpace.proj (.inr (.inl r)) : Hierarchy A Q G →L[ℝ] ℝ).hasTemperateGrowth))
    exact (Ge.sum univ fun a _ => c1 a).add (Ge.sum univ fun r _ => c2 r)
  refine ⟨hfld (1 / (1 + D)) 1, 1, ?_, terms, Ge.of_temp (temp_nprior M V),
    fun i => Ge.temp (MdlRunEx.Poly.temp (pψ i) (L i)) (growth i), MdlNetRun.low_of M V0 le_rfl fun i x => (L i).nonneg _⟩
  refine model_hier ε0 (by nlinarith) zero_le_one V0 (Φ := fun x => 1 + ∑ i, ψ i (η i x)) (D := 2 * B) sL one ρ0 low'
    ((Differentiable.fun_sum fun i _ => ((L i).smooth.differentiable (by simp)).comp (dη i)).const_add 1) fun x => ?_
  choose d d1 d2 using fun i => hD i x (1 / (1 + D)) ε0
  have κ0 := fac_pos ε0 zero_le_one x
  have κ1 := fac_le ε0 (by nlinarith) zero_le_one x
  have h1 := hB x (hfld (1 / (1 + D)) 1 x) d (1 + 1 / (1 + D) / (1 + 1 * ‖eff x‖)) (1 / (1 + D) * D) (by linarith)
    (by rw [hη]; exact d1) (by rw [hη]; exact d2)
  have g0 : 0 ≤ ∑ i, ‖fderiv ℝ (ψ i) (η i x)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h2 := mul_nonneg (show 0 ≤ 1 + 1 / (1 + D) / (1 + 1 * ‖eff x‖) - 1 / (1 + D) * D by nlinarith) g0
  have h3 := mul_le_mul_of_nonneg_right κ1 B0
  linarith

end several

end Bridge

end RTS.Paper.Thermostat
