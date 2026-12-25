import RTS.Models.ModelAlgorithm.ExponentialGrowthPosteriors
import RTS.Models.Posteriors.NeuralNetworks
import RTS.Models.Posteriors.HierarchicalNonCentered
import RTS.Models.Posteriors.HierarchicalCentered
import RTS.Models.Posteriors.ConvexAndGlmModels

/-!
# Algorithm 2 for networks and hierarchical models (paper: `thm:models`)

These instances show that the assumptions of the theorem hold in practice. Each one gives the potential, the score of a data point and
the check of the algorithm explicitly.
* `network`: Bayesian neural networks of any depth and width, for losses that grow at most polynomially (`Poly`). `likelihoods` shows
  that the normal, the logistic, the softmax and the Student likelihood are of this kind;
* `hierarchical`: hierarchical models in non-centered form with unknown scales, for the same losses;
* `schools`: the eight schools in centered form;
* `poisson`: Poisson regression with the log link, where the score grows exponentially.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff Nat

namespace RTS.MdlRunEx

open MdlDefs MdlNetBase MdlNetAct MdlNetLoss MdlNetPrior MdlHierField CutSharp BatchVar MdlRunMain MdlRunRadius MdlRunGrow

universe v

/-- A parameter as a function of the vector of all parameters. -/
theorem coord {D : Type*} [Fintype D] (j : D) : Ge fun x : EuclideanSpace ℝ D => x j := Ge.of_temp (temp_coord j)

/-- The exponential of a multiple of a parameter. -/
theorem exp_coord {D : Type*} [Fintype D] (k : ℝ) (j : D) : Ge fun x : EuclideanSpace ℝ D => exp (k * x j) :=
  Ge.exp (k • (EuclideanSpace.proj j : EuclideanSpace ℝ D →L[ℝ] ℝ))

/-- The predictor of a hierarchical model. -/
theorem pred_growth {A R G S : Type*} [Fintype A] [Fintype R] [Fintype G] (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (s : S) :
    Ge (MdlHier.pred X Z grp s) := by
  have h1 : Ge fun x : Par A R G => ∑ a, X s a * mu x a :=
    Ge.sum univ fun a _ => (Ge.const (X s a)).mul (coord (D := A ⊕ R ⊕ G) (Sum.inl a))
  have h2 : Ge fun x : Par A R G => ∑ r, Z s r * (exp (ta x (grp r)) * ze x r) := Ge.sum univ fun r _ => by
    have e := exp_coord (D := A ⊕ R ⊕ G) 1 (Sum.inr (Sum.inr (grp r)))
    simp only [one_mul] at e
    exact (Ge.const (Z s r)).mul (e.mul (coord (D := A ⊕ R ⊕ G) (Sum.inr (Sum.inl r))))
  exact h1.add h2

section losses

variable {H : Type*} [NormedAddCommGroup H]

/-- The function grows at most polynomially. -/
def Poly (ℓ : H → ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ t, ℓ t ≤ C * (1 + ‖t‖) ^ k

/-- If a loss grows at most polynomially, then all its derivatives do. -/
theorem Poly.temp [NormedSpace ℝ H] {ℓ : H → ℝ} (q : Poly ℓ) (h : Loss ℓ) : ℓ.HasTemperateGrowth := by
  obtain ⟨C, k, hC⟩ := q
  refine ⟨h.smooth, fun i => ?_⟩
  obtain ⟨A, m, A0, hA⟩ := h.growth.nonneg h.nonneg i
  refine ⟨(k + 1) * m, A * (1 + |C|) ^ m, fun t => (hA t).trans ?_⟩
  have b : 1 ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
  have l0 := h.nonneg t
  rw [mul_assoc, pow_mul, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) A0
  have c1 : 1 + ‖t‖ ≤ (1 + ‖t‖) ^ (k + 1) := le_self_pow₀ b (by omega)
  have c2 : ℓ t ≤ |C| * (1 + ‖t‖) ^ (k + 1) :=
    (hC t).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ b (Nat.le_succ k)) (by positivity) (abs_nonneg C))
  linarith

/-- The distance from `y` is at most a multiple of `1 + |t|`. -/
theorem sub_sq_le (t y : ℝ) : (t - y) ^ 2 ≤ (1 + |y|) ^ 2 * (1 + ‖t‖) ^ 2 := by
  rw [← mul_pow, ← sq_abs (t - y), norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  nlinarith [abs_nonneg t, abs_nonneg y, mul_nonneg (abs_nonneg y) (abs_nonneg t)]

/-- **Likelihoods that grow at most polynomially**: the normal, the logistic, the softmax and the Student likelihood. They are losses
by `MdlNetLoss.normal`, `MdlNetLoss.logistic`, `MdlNetMore.softmax` and `MdlNetMore.student`. -/
theorem likelihoods {ι : Type*} [Fintype ι] : (∀ y s : ℝ, Poly fun t : ℝ => (t - y) ^ 2 / (2 * s ^ 2)) ∧
    (∀ y : ℝ, Poly fun t : ℝ => log (1 + exp (-(y * t)))) ∧ (∀ y : ι, Poly fun f : ι → ℝ => log (∑ j, exp (f j)) - f y) ∧
    ∀ y a b : ℝ, 0 ≤ a → 0 ≤ b → Poly fun t : ℝ => a * log (1 + b * (t - y) ^ 2) := by
  refine ⟨fun y s => ⟨(1 + |y|) ^ 2 / (2 * s ^ 2), 2, fun t => ?_⟩, fun y => ⟨1 + |y|, 1, fun t => ?_⟩, fun y => ?_,
    fun y a b a0 b0 => ⟨a * (b * (1 + |y|) ^ 2), 2, fun t => ?_⟩⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sub_sq_le t y) (by positivity)
  · have e : 1 + exp (-(y * t)) ≤ exp (1 + |y * t|) := by
      have h1 : exp (-(y * t)) ≤ exp |y * t| := exp_le_exp.mpr ((le_abs_self _).trans (abs_neg _).le)
      have h2 : 1 ≤ exp |y * t| := one_le_exp (abs_nonneg _)
      have h3 := add_one_le_exp (1 : ℝ)
      rw [exp_add]
      nlinarith
    refine ((log_le_iff_le_exp (by positivity)).mpr e).trans ?_
    rw [abs_mul, norm_eq_abs, pow_one]
    nlinarith [abs_nonneg t, abs_nonneg y]
  · obtain ⟨k, C, h⟩ := ((MdlNetMore.temp_lse ⟨y, mem_univ y⟩).fun_sub (MdlNetMore.temp_proj y)).2 0
    refine ⟨C, k, fun f => (le_abs_self _).trans ?_⟩
    have := h f
    rwa [norm_iteratedFDeriv_zero, norm_eq_abs] at this
  · have q : 0 ≤ b * (t - y) ^ 2 := by positivity
    have h1 : log (1 + b * (t - y) ^ 2) ≤ b * (t - y) ^ 2 := by
      linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 + b * (t - y) ^ 2)]
    calc _ ≤ a * (b * ((1 + |y|) ^ 2 * (1 + ‖t‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (sub_sq_le t y) b0)) a0
      _ = _ := by ring

end losses

variable {J : Type*} [Fintype J] [DecidableEq J] {S : Type*} [Fintype S] [MeasurableSpace (J → S)]
  [MeasurableSingletonClass ((J → S) × (J → S))] {ν : Measure ((J → S) × (J → S))} [IsProbabilityMeasure ν]
  {p : S → ℝ} (p0 : ∀ s, 0 < p s) (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr p) b)
  {γ κ K : ℝ} (γ0 : 0 < γ) (κ0 : 0 < κ) (K0 : 0 < K)
include p0 p1 hN hν γ0 κ0 K0

section network

open MdlNet

variable {ι : ℕ → Type*} {l : ℕ} [∀ k, Fintype (ι k)]

/-- **Bayesian neural networks.** The network has `l` hidden layers of any widths with the activation function `σ`. The data point `s`
has the input `x s`, and its loss `ℓ s` grows at most polynomially in the output of the network. The weights and biases have the
priors `N(m i, u i)`. The algorithm draws the data point `s` with the probability `p s`. -/
theorem network {σ : ℝ → ℝ} {a : ℝ} (hσ : Act σ a) (x : S → ι 0 → ℝ) {ℓ : S → (ι (l + 1) → ℝ) → ℝ} (hℓ : ∀ s, Loss (ℓ s))
    (qℓ : ∀ s, Poly (ℓ s)) (m : Wts ι l → ℝ) {u : Wts ι l → ℝ} (u0 : ∀ i, 0 < u i) {c : ℝ} (c1 : 1 ≤ c)
    (z₀ : EuclideanSpace ℝ (Wts ι l) × EuclideanSpace ℝ (Wts ι l)) :
    Works.{v} (fun θ => c + ∑ s, ℓ s (net σ θ (x s)) + ∑ i, (θ i - m i) ^ 2 / (2 * u i)) (fun θ => ‖θ‖ ^ 2) p
      (score (nprior m u) (fun s θ => ℓ s (net σ θ (x s))) p) ν γ κ (radius K) z₀ := by
  obtain ⟨⟨ε, ε0, hM⟩, sm⟩ := model (l := l) hσ x hℓ m u0 c1
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc m u0
  refine posterior (hM ε ε0 le_rfl) (c := c) (fun θ => rfl) sm (Ge.of_temp (temp_nprior m u)) (fun s => ?_) ρ0 (C := C)
    (fun θ => (low θ).trans ?_) p0 p1 hN hν γ0 κ0 K0 z₀
  · have t := MdlNetLayer.out_temp (N := full ι l) (l := l) hσ.temperate (x s)
    simp only [net_eq] at t
    exact Ge.temp ((qℓ s).temp (hℓ s)) (Ge.of_temp t)
  · have : 0 ≤ ∑ s, ℓ s (net σ θ (x s)) := sum_nonneg fun s _ => (hℓ s).nonneg _
    change _ ≤ c + ∑ s, ℓ s (net σ θ (x s)) + nprior m u θ + C
    linarith

end network

section hierarchical

variable {A R G : Type*} [Fintype A] [Fintype R] [Fintype G]

/-- **Hierarchical models in non-centered form.** The data point `s` has the predictor `∑ a, X s a μ a + ∑ r, Z s r e^{τ (grp r)} z r`
and the loss `ℓ s`, which grows at most polynomially in the predictor. The priors are `μ a ~ N(m a, u a)`, `z r ~ N(0, 1)` and `τ g ~ N(t g, w g)`. The
algorithm draws the data point `s` with the probability `p s`. -/
theorem hierarchical (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s))
    (qℓ : ∀ s, Poly (ℓ s)) (m : A → ℝ) {u : A → ℝ} (u0 : ∀ a, 0 < u a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g)
    {c : ℝ} (c1 : 1 ≤ c) (z₀ : Par A R G × Par A R G) :
    Works.{v} (fun x : Par A R G => c + ∑ s, ℓ s (MdlHier.pred X Z grp s x) +
      (∑ a, (mu x a - m a) ^ 2 / (2 * u a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g))) (fun x => ‖x‖ ^ 2) p
      (score (fun x => ∑ a, (mu x a - m a) ^ 2 / (2 * u a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g))
        (fun s x => ℓ s (MdlHier.pred X Z grp s x)) p) ν γ κ (radius K) z₀ := by
  obtain ⟨⟨ε, ε0, hM⟩, sm⟩ := MdlHier.model X Z grp hℓ m u0 t w0 c1
  have V0 : ∀ j, 0 < (Sum.elim u (Sum.elim (fun _ => 1) w) : A ⊕ R ⊕ G → ℝ) j := by rintro (a | r | g); exacts [u0 a, one_pos, w0 g]
  have e : (fun x : Par A R G => ∑ a, (mu x a - m a) ^ 2 / (2 * u a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g)) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) t)) (Sum.elim u (Sum.elim (fun _ => 1) w)) := funext fun x => by
    rw [nprior_par]; simp only [sub_zero, mul_one]
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc (Sum.elim m (Sum.elim (fun _ => 0) t)) V0
  have eR : Ge fun x : Par A R G =>
      ∑ a, (mu x a - m a) ^ 2 / (2 * u a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) := by
    rw [e]; exact Ge.of_temp (temp_nprior _ _)
  refine posterior (hM ε ε0 le_rfl) (c := c) (fun x => rfl) sm eR (fun s => Ge.temp ((qℓ s).temp (hℓ s)) (pred_growth X Z grp s)) ρ0
    (C := C) (fun x => ?_) p0 p1 hN hν γ0 κ0 K0 z₀
  have h1 := low x
  rw [← congrFun e x] at h1
  have : 0 ≤ ∑ s, ℓ s (MdlHier.pred X Z grp s x) := sum_nonneg fun s _ => (hℓ s).nonneg _
  linarith

/-- **The eight schools in centered form**, with any number of schools. The school `s` has the effect `θ s ~ N(μ, e^{2 τ})` and the
observation `y s ~ N(θ s, u s)`. The priors are `μ ~ N(m, a)` and `τ ~ N(t, w)`. A batch consists of schools. -/
theorem schools (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 < u s) (m : ℝ) {a : ℝ} (a0 : 0 < a) (t : ℝ) {w : ℝ} (w0 : 0 < w) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ z₀ : Par Unit S Unit × Par Unit S Unit, Works.{v} (fun x : Par Unit S Unit => c +
      ∑ s, ((ze x s - mu x ()) ^ 2 * exp (-2 * ta x ()) / 2 + ta x ()) +
      (∑ s, (ze x s - y s) ^ 2 / (2 * u s) + (mu x () - m) ^ 2 / (2 * a) + (ta x () - t) ^ 2 / (2 * w))) (fun x => ‖x‖ ^ 2) p
      (score (fun x => ∑ s, ((ze x s - mu x ()) ^ 2 * exp (-2 * ta x ()) / 2 + ta x ()) + (mu x () - m) ^ 2 / (2 * a) +
        (ta x () - t) ^ 2 / (2 * w)) (fun s x => (ze x s - y s) ^ 2 / (2 * u s)) p) ν γ κ (radius K) z₀ := by
  obtain ⟨c₀, H⟩ := MdlHierCentered.schools y u0 m a0 t w0
  refine ⟨c₀, fun c hc z₀ => ?_⟩
  obtain ⟨hM, sm⟩ := H c hc
  have cμ : Ge fun x : Par Unit S Unit => mu x () := coord (D := Unit ⊕ S ⊕ Unit) (Sum.inl ())
  have cτ : Ge fun x : Par Unit S Unit => ta x () := coord (D := Unit ⊕ S ⊕ Unit) (Sum.inr (Sum.inr ()))
  have cθ : ∀ s, Ge fun x : Par Unit S Unit => ze x s := fun s => coord (D := Unit ⊕ S ⊕ Unit) (Sum.inr (Sum.inl s))
  have ce : Ge fun x : Par Unit S Unit => exp (-2 * ta x ()) :=
    exp_coord (D := Unit ⊕ S ⊕ Unit) (-2) (Sum.inr (Sum.inr ()))
  have sq : ∀ {f : Par Unit S Unit → ℝ}, Ge f → ∀ b d : ℝ, Ge fun x => (f x - b) ^ 2 / d := fun {f} hf b d => by
    have h := ((hf.add (Ge.const (-b))).mul (hf.add (Ge.const (-b)))).mul (Ge.const d⁻¹)
    refine (congrArg Ge (funext fun x => ?_)).mp h
    rw [div_eq_mul_inv]; ring
  have V0 : ∀ j, 0 < (Sum.elim (fun _ => a) (Sum.elim u fun _ => w) : Unit ⊕ S ⊕ Unit → ℝ) j := by
    rintro (b | r | b); exacts [a0, u0 r, w0]
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc (Sum.elim (fun _ => m) (Sum.elim y fun _ => t)) V0
  refine posterior hM (c := c) (fun x => by ring) sm ?_ (fun s => sq (cθ s) (y s) (2 * u s)) (half_pos ρ0)
    (C := C - c + Fintype.card S ^ 2 / (2 * ρ)) (fun x => ?_) p0 p1 hN hν γ0 κ0 K0 z₀
  · refine ((Ge.sum univ fun s _ => ?_).add (sq cμ m (2 * a))).add (sq cτ t (2 * w))
    have h := (((((cθ s).add ((Ge.const (-1)).mul cμ)).mul ((cθ s).add ((Ge.const (-1)).mul cμ))).mul ce).mul (Ge.const 2⁻¹)).add cτ
    refine (congrArg Ge (funext fun x => ?_)).mp h
    ring
  · have h1 := low x
    rw [nprior_par] at h1
    simp only [univ_unique, PUnit.default_eq_unit, sum_singleton] at h1
    have h2 : |ta x ()| ≤ ‖x‖ := coord_le x (.inr (.inr ()))
    have h3 : 0 ≤ ∑ s, (ze x s - mu x ()) ^ 2 * exp (-2 * ta x ()) / 2 := sum_nonneg fun s _ => by positivity
    have h4 : -(Fintype.card S * ‖x‖) ≤ Fintype.card S * ta x () := by
      have := mul_le_mul_of_nonneg_left ((neg_abs_le (ta x ())).trans' (neg_le_neg h2)) (Nat.cast_nonneg (α := ℝ) (Fintype.card S))
      linarith
    have h5 : Fintype.card S * ‖x‖ ≤ ρ / 2 * ‖x‖ ^ 2 + Fintype.card S ^ 2 / (2 * ρ) := by
      have : 0 ≤ (ρ * ‖x‖ - Fintype.card S) ^ 2 / (2 * ρ) := by positivity
      have e : (ρ * ‖x‖ - Fintype.card S) ^ 2 / (2 * ρ) =
          ρ / 2 * ‖x‖ ^ 2 + Fintype.card S ^ 2 / (2 * ρ) - Fintype.card S * ‖x‖ := by field_simp; ring
      linarith
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith

end hierarchical

/-- **Poisson regression** with the log link. The data point `s` has the covariates `X s` and the count `n s` with the mean
`exp (∑ j, X s j β j)`. The coefficients have the priors `N(m j, u j)`. The scores grow exponentially in `β`. -/
theorem poisson {D : Type*} [Fintype D] (X : S → D → ℝ) (n : S → ℕ) (m : D → ℝ) {u : D → ℝ} (u0 : ∀ j, 0 < u j)
    (z₀ : EuclideanSpace ℝ D × EuclideanSpace ℝ D) :
    Works.{v} (fun β : EuclideanSpace ℝ D => 1 + ∑ s, (exp (∑ j, X s j * β j) - n s * ∑ j, X s j * β j + log (n s)!) +
      ∑ j, (β j - m j) ^ 2 / (2 * u j)) (fun β => ‖β‖ ^ 2) p
      (score (nprior m u) (fun s β => exp (∑ j, X s j * β j) - n s * ∑ j, X s j * β j + log (n s)!) p) ν γ κ (radius K) z₀ := by
  obtain ⟨hM, sm⟩ := MdlNetConvex.glm X (fun s => MdlNetLoss.poisson (n s)) m u0 le_rfl
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc m u0
  refine posterior hM (c := 1) (fun β => rfl) sm (Ge.of_temp (temp_nprior m u)) (fun s => ?_) ρ0 (C := C)
    (fun β => (low β).trans ?_) p0 p1 hN hν γ0 κ0 K0 z₀
  · have h1 := Ge.exp (∑ j, X s j • (EuclideanSpace.proj j : EuclideanSpace ℝ D →L[ℝ] ℝ))
    have h2 := Ge.of_temp (∑ j, X s j • (EuclideanSpace.proj j : EuclideanSpace ℝ D →L[ℝ] ℝ)).hasTemperateGrowth
    refine (congrArg Ge (funext fun β => ?_)).mp ((h1.add ((Ge.const (-(n s : ℝ))).mul h2)).add (Ge.const (log (n s)!)))
    simp [sub_eq_add_neg]
  · have : 0 ≤ ∑ s, (exp (∑ j, X s j * β j) - n s * ∑ j, X s j * β j + log (n s)!) :=
      sum_nonneg fun s _ => (MdlNetLoss.poisson (n s)).nonneg _
    change _ ≤ 1 + ∑ s, (exp (∑ j, X s j * β j) - n s * ∑ j, X s j * β j + log (n s)!) + nprior m u β + C
    linarith

end RTS.MdlRunEx
