import RTS.Models.ModelAlgorithm.AlgorithmUnknownNoise
import RTS.Models.Posteriors.SharedWeights
import RTS.Models.Posteriors.RescaledModels

/-!
# Algorithm 2 for all posteriors of the proposition on models (paper: `prop:models`, `cor:models-examples`)

`Post` collects what the theorem on Algorithm 2 needs from a posterior with the potential `c + ∑ s, ℓ s + R`, and `Post.works` applies the theorem
`MdlRunGrow.posterior`. The instances are the parts of the proposition.
* `glm`: generalized linear models, for losses that grow at most exponentially (`poisson_exp` is an example). By `loss_ge` their derivatives do so too.
* `shared`, `network`: networks with any number of layers, also with shared weights, for losses that grow at most polynomially.
* `noncentered`, `half`: hierarchical models in non-centered form, with normal priors on the logarithms of the scales or half-normal priors on the scales.
* `centered`: hierarchical linear models in centered form.
* `noise` with `linear_noise`, `shared_noise`, `hier_noise`: unknown noise levels.
* `Post.rescale`, `Post.rescale_noise`: all of them in rescaled and shifted coordinates.
* `logistic_standard`, `logistic_works`: the hierarchical logistic regression whose parameters all have standard normal priors.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetRun

open MdlDefs MdlNetBase MdlNetBlock MdlNetAct MdlNetLoss MdlNetPrior MdlNetLayer MdlHierField MdlNetSigmaField MdlNetSigma MdlNetScale
  CutSharp BatchVar MdlRunMain MdlRunRadius MdlRunGrow MdlRunEx

universe v

section general

/-- Composition with an affine map. -/
theorem ge_affine {Z G H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : G → H} (hf : Ge f) (T : Z →L[ℝ] G) (b : G) : Ge fun x => f (T x + b) :=
  Ge.comp hf.1 ((Ge.of_temp T.hasTemperateGrowth).add (Ge.const b)) fun i => by
    obtain ⟨C, C0, hC⟩ := hf.iter i
    refine El.of (a := C * exp (C * ‖b‖)) (b := C * ‖T‖) (by positivity) fun x => (hC (T x + b)).trans ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) C0
    have h1 : ‖T x + b‖ ≤ ‖T‖ * ‖x‖ + ‖b‖ := (norm_add_le (T x) b).trans (by linarith [T.le_opNorm x])
    linarith [mul_le_mul_of_nonneg_left h1 C0]

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {S : Type*} [Fintype S]
  {F : E → E} {c : ℝ} {ℓ : S → E → ℝ} {R : E → ℝ}

/-- The potential `c + ∑ s, ℓ s + R`. -/
def pot (c : ℝ) (ℓ : S → E → ℝ) (R : E → ℝ) (x : E) : ℝ := c + ∑ s, ℓ s x + R x

/-- **What the theorem on Algorithm 2 needs from a posterior.** The potential is a model with the field `F`, it grows at least quadratically, and the losses
`ℓ s` of the data points are slow relative to it. The derivatives of the losses and of the part `R` of the prior grow at most exponentially. -/
structure Post (F : E → E) (c : ℝ) (ℓ : S → E → ℝ) (R : E → ℝ) : Prop where
  model : Model (pot c ℓ R) F
  slow : ∀ s, Sm (pot c ℓ R) (ℓ s)
  prior : Ge R
  loss : ∀ s, Ge (ℓ s)
  low : ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, ρ * ‖x‖ ^ 2 ≤ pot c ℓ R x + C

/-- **Algorithm 2 for such a posterior.** The data point `s` is drawn with the probability `p s > 0`. -/
theorem Post.works [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → S)]
    [MeasurableSingletonClass ((J → S) × (J → S))] {ν : Measure ((J → S) × (J → S))} [IsProbabilityMeasure ν] {p : S → ℝ} (P : Post F c ℓ R)
    (p0 : ∀ s, 0 < p s) (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr p) b) {γ κ K : ℝ} (γ0 : 0 < γ)
    (κ0 : 0 < κ) (K0 : 0 < K) (z₀ : E × E) : Works.{v} (pot c ℓ R) (fun x => ‖x‖ ^ 2) p (score R ℓ p) ν γ κ (radius K) z₀ := by
  obtain ⟨ρ, C, ρ0, low⟩ := P.low
  exact posterior P.model (c := c) (fun x => rfl) P.slow P.prior P.loss ρ0 low p0 p1 hN hν γ0 κ0 K0 z₀

/-- The same posterior in other coordinates. -/
theorem Post.affine [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (P : Post F c ℓ R) (A : E' ≃L[ℝ] E) (b : E) {k : ℝ} (k0 : 0 < k)
    (hk : ∀ y, k * ⟪y, F y⟫ ≤ ⟪A.symm y, A.symm (F y)⟫) :
    Post (fun x => A.symm (F (A x + b))) c (fun s x => ℓ s (A x + b)) fun x => R (A x + b) where
  model := MdlNetScale.affine P.model A b k0 hk
  slow s := sm_affine P.model (P.slow s) A b
  prior := ge_affine P.prior (A : E' →L[ℝ] E) b
  loss s := ge_affine (P.loss s) (A : E' →L[ℝ] E) b
  low := by
    obtain ⟨ρ, C, ρ0, low⟩ := P.low
    obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y, ‖A.symm y‖ ≤ M * ‖y‖ := ⟨‖(A.symm : E →L[ℝ] E')‖ + 1, by positivity, fun y => by
      have h1 := (A.symm : E →L[ℝ] E').le_opNorm y
      have h2 : ‖A.symm y‖ ≤ ‖(A.symm : E →L[ℝ] E')‖ * ‖y‖ := h1
      nlinarith [norm_nonneg y]⟩
    refine ⟨ρ / (2 * M ^ 2), C + ρ * ‖b‖ ^ 2, by positivity, fun x => ?_⟩
    have h1 : ‖x‖ ≤ M * (‖A x + b‖ + ‖b‖) := by
      have h2 := hM (A x + b - b)
      rw [add_sub_cancel_right, A.symm_apply_apply] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (by simpa using norm_sub_le (A x + b) b) M0.le)
    have h3 : ‖x‖ ^ 2 ≤ 2 * M ^ 2 * (‖A x + b‖ ^ 2 + ‖b‖ ^ 2) := by
      have h4 := pow_le_pow_left₀ (norm_nonneg x) h1 2
      have h5 : (M * (‖A x + b‖ + ‖b‖)) ^ 2 = 2 * M ^ 2 * (‖A x + b‖ ^ 2 + ‖b‖ ^ 2) - M ^ 2 * (‖A x + b‖ - ‖b‖) ^ 2 := by ring
      nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg (‖A x + b‖ - ‖b‖))]
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ρ / (2 * M ^ 2) by positivity)
    have h7 : ρ / (2 * M ^ 2) * (2 * M ^ 2 * (‖A x + b‖ ^ 2 + ‖b‖ ^ 2)) = ρ * ‖A x + b‖ ^ 2 + ρ * ‖b‖ ^ 2 := by field_simp
    have h8 := low (A x + b)
    change _ ≤ pot c ℓ R (A x + b) + _
    linarith

end general

section rescale

variable {J S H : Type*} [Fintype J] [Fintype S] [Fintype H] {F : EuclideanSpace ℝ J → EuclideanSpace ℝ J} {c : ℝ}

/-- **Rescaled and shifted parameters.** The coordinates are `x` with `y j = q j * x j + b j`. -/
theorem Post.rescale {ℓ : S → EuclideanSpace ℝ J → ℝ} {R : EuclideanSpace ℝ J → ℝ} (P : Post F c ℓ R) (hF : Diag F) {q : J → ℝ}
    (q0 : ∀ j, 0 < q j) (b : J → ℝ) : ∃ F', Post F' c (fun s (x : EuclideanSpace ℝ J) => ℓ s (toLp 2 fun j => q j * x j + b j))
      fun x => R (toLp 2 fun j => q j * x j + b j) := by
  have Q0 : 0 ≤ ∑ j, q j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  refine ⟨_, P.affine (mulq q q0) (toLp 2 b) (k := 1 / (1 + ∑ j, q j ^ 2)) (by positivity) fun y => ?_⟩
  obtain ⟨a, a0, ha⟩ := hF y
  exact mulq_inner q0 a0 ha

/-- **Rescaled and shifted parameters in models with unknown noise levels.** -/
theorem Post.rescale_noise {ℓ : S → WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) → ℝ}
    {R : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H) → ℝ} (P : Post (nfld F) c ℓ R) (hF : Diag F) {q : J → ℝ} (q0 : ∀ j, 0 < q j)
    {r : H → ℝ} (r0 : ∀ g, 0 < r g) (b : J → ℝ) (d : H → ℝ) : ∃ F', Post F' c
      (fun s (z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H)) =>
        ℓ s (toLp 2 (toLp 2 fun j => q j * z.fst j + b j, toLp 2 fun g => r g * z.snd g + d g)))
      fun z => R (toLp 2 (toLp 2 fun j => q j * z.fst j + b j, toLp 2 fun g => r g * z.snd g + d g)) :=
  ⟨_, P.affine (mulqr q q0 r r0) (toLp 2 (toLp 2 b, toLp 2 d)) (mulqr_pos q r) (mulqr_inner hF q0 r0)⟩

end rescale

section parts

variable {J S H : Type*} [Fintype J] [Fintype S] [Fintype H]

/-- Nonnegative losses and normal priors give quadratic growth. -/
theorem low_of (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) {c : ℝ} (c1 : 1 ≤ c) {ℓ : S → EuclideanSpace ℝ J → ℝ} (h : ∀ s x, 0 ≤ ℓ s x) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, ρ * ‖x‖ ^ 2 ≤ pot c ℓ (nprior m v) x + C := by
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc m v0
  refine ⟨ρ, C, ρ0, fun x => ?_⟩
  have h1 : 0 ≤ ∑ s, ℓ s x := sum_nonneg fun s _ => h s x
  have h2 := low x
  simp only [pot]
  linarith

/-- **If a loss grows at most exponentially, then all its derivatives do.** They are bounded by polynomials in `|t|` and in the loss. -/
theorem loss_ge {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ℓ : H → ℝ} (h : Loss ℓ)
    (e : ∃ C k : ℝ, ∀ t, ℓ t ≤ C * exp (k * ‖t‖)) : Ge ℓ := by
  obtain ⟨C, k, hC⟩ := e
  have e1 : El ℓ := El.of (a := |C|) (b := k) (abs_nonneg C) fun t => by
    rw [abs_of_nonneg (h.nonneg t)]
    exact (hC t).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le)
  refine Ge.of_iter h.smooth fun i => ?_
  obtain ⟨A, n, A0, hA⟩ := h.growth.nonneg h.nonneg i
  refine ((El.const A).mul (((((El.const 1).add El.norm).add e1)).pow n)).mono fun t => ?_
  rw [abs_norm]
  exact (hA t).trans (le_abs_self _)

/-- The Poisson loss with the logarithmic link grows at most exponentially. -/
theorem poisson_exp (n : ℕ) : ∃ C k : ℝ, ∀ t : ℝ, exp t - n * t + log (n.factorial) ≤ C * exp (k * ‖t‖) := by
  have l0 : 0 ≤ log (n.factorial : ℝ) := log_nonneg (mod_cast n.factorial_pos)
  refine ⟨1 + n + log (n.factorial), 1, fun t => ?_⟩
  have h1 : exp t ≤ exp ‖t‖ := exp_le_exp.mpr (le_abs_self t)
  have h2 : ‖t‖ ≤ exp ‖t‖ := by linarith [add_one_le_exp ‖t‖]
  have h3 : 1 ≤ exp ‖t‖ := one_le_exp (norm_nonneg t)
  have h4 : (n : ℝ) * -t ≤ n * exp ‖t‖ := mul_le_mul_of_nonneg_left ((neg_le_abs t).trans h2) (Nat.cast_nonneg n)
  have h5 := le_mul_of_one_le_right l0 h3
  have h6 : (1 + n + log (n.factorial : ℝ)) * exp ‖t‖ = exp ‖t‖ + n * exp ‖t‖ + log (n.factorial : ℝ) * exp ‖t‖ := by ring
  rw [one_mul, h6]
  linarith

/-- A linear predictor. -/
theorem lin_ge (a : J → ℝ) : Ge fun β : EuclideanSpace ℝ J => ∑ j, a j * β j :=
  Ge.sum univ fun j _ => (Ge.const (a j)).mul (coord j)

/-- **Part (i), generalized linear models.** The losses grow at most exponentially in the linear predictor. -/
theorem glm (X : S → J → ℝ) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (eℓ : ∀ s, ∃ C k : ℝ, ∀ t, ℓ s t ≤ C * exp (k * ‖t‖)) (m : J → ℝ)
    {v : J → ℝ} (v0 : ∀ j, 0 < v j) {c : ℝ} (c1 : 1 ≤ c) : ∃ F, Diag F ∧ Post F c
      (fun s (β : EuclideanSpace ℝ J) => ℓ s (∑ j, X s j * β j)) fun β => ∑ j, (β j - m j) ^ 2 / (2 * v j) := by
  obtain ⟨hM, sm⟩ := MdlNetConvex.glm X hℓ m v0 c1
  refine ⟨_, diag_id, hM, sm, Ge.of_temp (temp_nprior m v), fun s => ?_, low_of m v0 c1 fun s β => (hℓ s).nonneg _⟩
  have h1 := (loss_ge (hℓ s) (eℓ s)).lin (∑ j, X s j • (EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ))
  refine (congrArg Ge (funext fun β => ?_)).mp h1
  congr 1
  simp

section networks

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {l : ℕ} {lay : J → ℕ} {σ : ℝ → ℝ} {κ : ℝ}

/-- **Part (ii), networks** with any number of layers, also with shared weights. The losses grow at most polynomially in the output. -/
theorem shared {N : Arch (EuclideanSpace ℝ J) ι} (hN : N.Local (blk lay) l) (hl : ∀ p, lay p ≤ l) (hσ : Act σ κ) (x : S → ι 0 → ℝ)
    {ℓ : S → (ι (l + 1) → ℝ) → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (qℓ : ∀ s, Poly (ℓ s)) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ p, 0 < v p) {c : ℝ}
    (c1 : 1 ≤ c) : ∃ F, Diag F ∧ Post F c (fun s θ => ℓ s (N.out σ l θ (x s))) fun θ => ∑ p, (θ p - m p) ^ 2 / (2 * v p) := by
  obtain ⟨⟨ε, ε0, hM⟩, sm⟩ := MdlNetShare.model hN hl hσ x hℓ m v0 c1
  exact ⟨_, diag_net hl (lt_min ε0 one_pos) (min_le_right ε 1), hM _ (lt_min ε0 one_pos) (min_le_left ε 1), sm, Ge.of_temp (temp_nprior m v),
    fun s => Ge.temp ((qℓ s).temp (hℓ s)) (Ge.of_temp (out_temp hσ.temperate (x s))), low_of m v0 c1 fun s θ => (hℓ s).nonneg _⟩

/-- **Part (ii), fully connected networks.** -/
theorem network (hσ : Act σ κ) (x : S → ι 0 → ℝ) {ℓ : S → (ι (l + 1) → ℝ) → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (qℓ : ∀ s, Poly (ℓ s))
    (m : MdlNet.Wts ι l → ℝ) {v : MdlNet.Wts ι l → ℝ} (v0 : ∀ p, 0 < v p) {c : ℝ} (c1 : 1 ≤ c) : ∃ F, Diag F ∧ Post F c
      (fun s θ => ℓ s (MdlNet.net σ θ (x s))) fun θ => ∑ p, (θ p - m p) ^ 2 / (2 * v p) := by
  have h := shared (N := MdlNet.full ι l) MdlNet.full_local MdlNet.lay_le hσ x hℓ qℓ m v0 c1
  simpa only [MdlNet.net_eq] using h

end networks

section hierarchical

variable {A Q G : Type*} [Fintype A] [Fintype Q] [Fintype G]

/-- The normal priors of a hierarchical model in non-centered form. -/
theorem prior_eq (m v : A → ℝ) (t w : G → ℝ) :
    (fun x : Par A Q G => ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g)) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) t)) (Sum.elim v (Sum.elim (fun _ => 1) w)) := funext fun x => by
  rw [nprior_par]; simp only [sub_zero, mul_one]

theorem var_pos {v : A → ℝ} (v0 : ∀ a, 0 < v a) {w : G → ℝ} (w0 : ∀ g, 0 < w g) :
    ∀ j, 0 < (Sum.elim v (Sum.elim (fun _ => 1) w) : A ⊕ Q ⊕ G → ℝ) j := by
  rintro (a | r | g); exacts [v0 a, one_pos, w0 g]

/-- **Part (iii), first form.** Hierarchical models in non-centered form with normal priors on the logarithms of the scales. -/
theorem noncentered (X : S → A → ℝ) (Z : S → Q → ℝ) (grp : Q → G) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (qℓ : ∀ s, Poly (ℓ s)) (m : A → ℝ)
    {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) {c : ℝ} (c1 : 1 ≤ c) : ∃ F, Diag F ∧ Post F c
      (fun s (x : Par A Q G) => ℓ s (MdlHier.pred X Z grp s x)) fun x =>
        ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) := by
  obtain ⟨⟨ε, ε0, hM⟩, sm⟩ := MdlHier.model X Z grp hℓ m v0 t w0 c1
  refine ⟨_, diag_hier (lt_min ε0 one_pos) (min_le_right ε 1) zero_le_one, hM _ (lt_min ε0 one_pos) (min_le_left ε 1), sm, ?_,
    fun s => Ge.temp ((qℓ s).temp (hℓ s)) (pred_growth X Z grp s), ?_⟩
  · rw [prior_eq]; exact Ge.of_temp (temp_nprior _ _)
  · rw [prior_eq]; exact low_of _ (var_pos v0 w0) c1 fun s x => (hℓ s).nonneg _

/-- **Part (iii), second form.** Hierarchical models in non-centered form with half-normal priors on the scales `|λ g|`. -/
theorem half (X : S → A → ℝ) (Z : S → Q → ℝ) (grp : Q → G) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (qℓ : ∀ s, Poly (ℓ s)) (m : A → ℝ)
    {v : A → ℝ} (v0 : ∀ a, 0 < v a) {w : G → ℝ} (w0 : ∀ g, 0 < w g) {c : ℝ} (c1 : 1 ≤ c) : ∃ F, Diag F ∧ Post F c
      (fun s (x : Par A Q G) => ℓ s (MdlHierHalf.pred X Z grp s x)) fun x =>
        ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, MdlHierHalf.la x g ^ 2 / (2 * w g) := by
  obtain ⟨⟨ε, ε0, hM⟩, sm⟩ := MdlHierHalf.model X Z grp hℓ m v0 w0 c1
  have e : (fun x : Par A Q G => ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, MdlHierHalf.la x g ^ 2 / (2 * w g)) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) fun _ => 0)) (Sum.elim v (Sum.elim (fun _ => 1) w)) := by
    rw [← prior_eq]; simp only [sub_zero]; rfl
  refine ⟨_, diag_net lay_le (lt_min ε0 one_pos) (min_le_right ε 1), hM _ (lt_min ε0 one_pos) (min_le_left ε 1), sm, ?_,
    fun s => Ge.temp ((qℓ s).temp (hℓ s)) (Ge.of_temp (MdlHierHalf.pred_temp X Z grp s)), ?_⟩
  · rw [e]; exact Ge.of_temp (temp_nprior _ _)
  · rw [e]; exact low_of _ (var_pos v0 w0) c1 fun s x => (hℓ s).nonneg _

/-- The square of the distance from a number. -/
theorem sq_ge {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → ℝ} (hf : Ge f) (b d : ℝ) : Ge fun x => (f x - b) ^ 2 / d := by
  have h := ((hf.add (Ge.const (-b))).mul (hf.add (Ge.const (-b)))).mul (Ge.const d⁻¹)
  refine (congrArg Ge (funext fun x => ?_)).mp h
  rw [div_eq_mul_inv]; ring

/-- **Part (iv).** Hierarchical linear models in centered form, if the observations determine all effects. -/
theorem centered (X : S → A → ℝ) (Z : S → Q → ℝ) (hZ : ∀ b : Q → ℝ, (∀ s, ∑ r, Z s r * b r = 0) → b = 0) (y : S → ℝ) {u : S → ℝ}
    (u0 : ∀ s, 0 < u s) (B : Q → A → ℝ) (grp : Q → G) (m : A → ℝ) {v : A → ℝ} (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ}
    (w0 : ∀ g, 0 < w g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∃ F, Diag F ∧ Post F c
      (fun s (x : Par A Q G) => (MdlHierCentered.obs X Z s x - y s) ^ 2 / (2 * u s)) fun x =>
        ∑ r, ((ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)) +
          ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) := by
  obtain ⟨c₁, H₁⟩ := MdlHierCentered.model X Z hZ y u0 B grp m v0 t w0
  obtain ⟨K, K0, hK⟩ := MdlHierCentered.obsmap_bound (G := G) X Z hZ
  have V0 : ∀ j, 0 < (Sum.elim u (Sum.elim v w) : S ⊕ A ⊕ G → ℝ) j := by rintro (s | a | g); exacts [u0 s, v0 a, w0 g]
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc (Sum.elim y (Sum.elim m t)) V0
  have cμ : ∀ a, Ge fun x : Par A Q G => mu x a := fun a => coord (D := A ⊕ Q ⊕ G) (.inl a)
  have cθ : ∀ r, Ge fun x : Par A Q G => ze x r := fun r => coord (D := A ⊕ Q ⊕ G) (.inr (.inl r))
  have cτ : ∀ g, Ge fun x : Par A Q G => ta x g := fun g => coord (D := A ⊕ Q ⊕ G) (.inr (.inr g))
  have cd : ∀ r, Ge fun x : Par A Q G => ze x r - ∑ a, B r a * mu x a := fun r => by
    refine (congrArg Ge (funext fun x => ?_)).mp ((cθ r).add (Ge.sum univ fun a _ => (Ge.const (-B r a)).mul (cμ a)))
    simp only [neg_mul, sum_neg_distrib, sub_eq_add_neg]
  refine ⟨c₁, fun c hc => ⟨hfld 1 0, diag_hier one_pos le_rfl le_rfl, ?_⟩⟩
  obtain ⟨hM, sm⟩ := H₁ c hc
  have e : (fun x : Par A Q G => c + ∑ r, ((ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)) +
      (∑ s, (MdlHierCentered.obs X Z s x - y s) ^ 2 / (2 * u s) + ∑ a, (mu x a - m a) ^ 2 / (2 * v a) +
        ∑ g, (ta x g - t g) ^ 2 / (2 * w g))) = pot c (fun s x => (MdlHierCentered.obs X Z s x - y s) ^ 2 / (2 * u s)) fun x =>
          ∑ r, ((ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r)) +
            ∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) := funext fun x => by simp only [pot]; ring
  rw [e] at hM sm
  refine ⟨hM, sm, ?_, fun s => ?_, ρ / (2 * K ^ 2), C + (Fintype.card Q : ℝ) ^ 2 / (2 * ρ) - c, by positivity, fun x => ?_⟩
  · refine ((Ge.sum univ fun r _ => ?_).add (Ge.sum univ fun a _ => sq_ge (cμ a) _ _)).add (Ge.sum univ fun g _ => sq_ge (cτ g) _ _)
    have h1 := ((((cd r).mul (cd r)).mul (exp_coord (D := A ⊕ Q ⊕ G) (-2) (.inr (.inr (grp r))))).mul (Ge.const 2⁻¹)).add (cτ (grp r))
    refine (congrArg Ge (funext fun x => ?_)).mp h1
    change _ * _ * exp (-2 * ta x (grp r)) * _ + _ = _
    ring
  · exact sq_ge ((Ge.sum univ fun a _ => (Ge.const (X s a)).mul (cμ a)).add (Ge.sum univ fun r _ => (Ge.const (Z s r)).mul (cθ r))) _ _
  · have h1 := low (MdlHierCentered.obsmap X Z x)
    have h2 : nprior (Sum.elim y (Sum.elim m t)) (Sum.elim u (Sum.elim v w)) (MdlHierCentered.obsmap X Z x) =
        ∑ s, (MdlHierCentered.obs X Z s x - y s) ^ 2 / (2 * u s) +
          (∑ a, (mu x a - m a) ^ 2 / (2 * v a) + ∑ g, (ta x g - t g) ^ 2 / (2 * w g)) := by
      simp only [nprior, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rfl
    have h3 : ∀ r ∈ (univ : Finset Q), -‖MdlHierCentered.obsmap X Z x‖ ≤
        (ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 + ta x (grp r) := fun r _ => by
      have h4 : |ta x (grp r)| ≤ ‖MdlHierCentered.obsmap X Z x‖ := coord_le (MdlHierCentered.obsmap X Z x) (.inr (.inr (grp r)))
      have h5 : 0 ≤ (ze x r - ∑ a, B r a * mu x a) ^ 2 * exp (-2 * ta x (grp r)) / 2 := by positivity
      linarith [neg_le_of_abs_le h4]
    have h6 := sum_le_sum h3
    rw [sum_const, card_univ, nsmul_eq_mul] at h6
    have h7 : (Fintype.card Q : ℝ) * ‖MdlHierCentered.obsmap X Z x‖ ≤
        ρ / 2 * ‖MdlHierCentered.obsmap X Z x‖ ^ 2 + (Fintype.card Q : ℝ) ^ 2 / (2 * ρ) := by
      have h8 : ρ / 2 * ‖MdlHierCentered.obsmap X Z x‖ ^ 2 + (Fintype.card Q : ℝ) ^ 2 / (2 * ρ) -
          Fintype.card Q * ‖MdlHierCentered.obsmap X Z x‖ = (ρ * ‖MdlHierCentered.obsmap X Z x‖ - Fintype.card Q) ^ 2 / (2 * ρ) := by
        field_simp; ring
      have h9 : 0 ≤ (ρ * ‖MdlHierCentered.obsmap X Z x‖ - Fintype.card Q) ^ 2 / (2 * ρ) := by positivity
      linarith
    have h10 : ρ / (2 * K ^ 2) * ‖x‖ ^ 2 ≤ ρ / 2 * ‖MdlHierCentered.obsmap X Z x‖ ^ 2 := by
      have h11 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) (hK x) 2) (show 0 ≤ ρ / (2 * K ^ 2) by positivity)
      have h12 : ρ / (2 * K ^ 2) * (K * ‖MdlHierCentered.obsmap X Z x‖) ^ 2 = ρ / 2 * ‖MdlHierCentered.obsmap X Z x‖ ^ 2 := by field_simp
      linarith
    rw [h2] at h1
    simp only [pot]
    linarith

end hierarchical

section noise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unknown noise levels.** The observation `y s` is normal with the mean `η s x` and the variance `u s + exp (2 λ (h s))`. -/
theorem noise {F : E → E} {R : E → ℝ} {η : S → E → ℝ} (hD : Desc F R η) (eR : Ge R) (eη : ∀ s, Ge (η s)) (h : S → H) (y : S → ℝ) {u : S → ℝ}
    (u0 : ∀ s, 0 ≤ u s) (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
      Post (nfld F) c (fun s (z : WithLp 2 (E × EuclideanSpace ℝ H)) => loss (u s) (y s) (η s z.fst) (z.snd (h s)))
        fun z => R z.fst + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g) := by
  obtain ⟨c₁, H₁⟩ := MdlNetSigma.model hD h y u0 t w0
  obtain ⟨c₂, r, r0, H₂⟩ := lower hD h y u0 t w0
  refine ⟨max c₁ c₂, fun c hc => ?_⟩
  obtain ⟨hM, sm⟩ := H₁ c ((le_max_left _ _).trans hc)
  refine ⟨hM, sm, ?_, fun s => ?_, r, 0, r0, fun z => ?_⟩
  · exact (eR.lin (fstL 2 ℝ E (EuclideanSpace ℝ H))).add ((Ge.of_temp (temp_nprior t w)).lin (sndL 2 ℝ E (EuclideanSpace ℝ H)))
  · exact MdlRunNoise.loss_growth (u0 s) (y s) ((eη s).lin (fstL 2 ℝ E (EuclideanSpace ℝ H)))
      ((EuclideanSpace.proj (h s) : EuclideanSpace ℝ H →L[ℝ] ℝ).comp (sndL 2 ℝ E (EuclideanSpace ℝ H)))
  · have h1 := H₂ c ((le_max_right _ _).trans hc) z
    simp only [pot]
    linarith

/-- **Part (v), linear regression** with unknown noise levels. -/
theorem linear_noise (X : S → J → ℝ) (m : J → ℝ) {v : J → ℝ} (v0 : ∀ j, 0 < v j) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s)
    (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) : ∃ F, Diag F ∧ ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Post (nfld F) c
      (fun s (z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H)) => loss (u s) (y s) (∑ j, X s j * z.fst j) (z.snd (h s)))
        fun z => ∑ j, (z.fst j - m j) ^ 2 / (2 * v j) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g) :=
  ⟨_, diag_id, noise (MdlNetNoise.linear_desc X m v0) (Ge.of_temp (temp_nprior m v)) (fun s => lin_ge (X s)) h y u0 t w0⟩

/-- **Part (v), networks** with any number of layers, also with shared weights, and unknown noise levels. -/
theorem shared_noise {ι : ℕ → Type*} [∀ k, Fintype (ι k)] {l : ℕ} {lay : J → ℕ} {σ : ℝ → ℝ} {κ : ℝ} {N : Arch (EuclideanSpace ℝ J) ι}
    (hN : N.Local (blk lay) l) (hl : ∀ p, lay p ≤ l) (hσ : Act σ κ) (x : S → ι 0 → ℝ) (o : S → ι (l + 1)) (m : J → ℝ) {v : J → ℝ}
    (v0 : ∀ p, 0 < v p) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s) (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) :
    ∃ F, Diag F ∧ ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Post (nfld F) c
      (fun s (z : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ H)) => loss (u s) (y s) (N.out σ l z.fst (x s) (o s)) (z.snd (h s)))
        fun z => ∑ p, (z.fst p - m p) ^ 2 / (2 * v p) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g) := by
  refine ⟨_, diag_net hl one_pos le_rfl, noise (MdlNetNoise.layered (η := fun s θ => N.out σ l θ (x s) (o s)) hl
    (fun s => pre_temp (layer_temp hσ.temperate (x s) l) (o s))
    (fun s θ => hasDerivAt_pi.1 (out_last hN (hσ.temperate.1.differentiable (by simp)) θ (x s)) (o s))
    (fun k hk => ?_) m v0 one_pos le_rfl) (Ge.of_temp (temp_nprior m v))
    (fun s => Ge.of_temp (pre_temp (layer_temp hσ.temperate (x s) l) (o s))) h y u0 t w0⟩
  obtain ⟨C, C0, h⟩ := out_err hN hσ hk
  refine ⟨κ ^ (l - k), C, pow_nonneg hσ.nonneg _, C0, fun s θ => ?_⟩
  obtain ⟨d, d1, d2⟩ := h θ (x s)
  exact ⟨d (o s), hasDerivAt_pi.1 d1 (o s), (norm_le_pi_norm _ (o s)).trans d2⟩

/-- **Part (v), hierarchical models** in the first non-centered form with unknown noise levels. -/
theorem hier_noise {A Q G : Type*} [Fintype A] [Fintype Q] [Fintype G] (X : S → A → ℝ) (Z : S → Q → ℝ) (grp : Q → G) (m : A → ℝ) {v : A → ℝ}
    (v0 : ∀ a, 0 < v a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s) (t' : H → ℝ)
    {w' : H → ℝ} (w0' : ∀ g, 0 < w' g) : ∃ F, Diag F ∧ ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Post (nfld F) c
      (fun s (z : WithLp 2 (Par A Q G × EuclideanSpace ℝ H)) => loss (u s) (y s) (MdlHier.pred X Z grp s z.fst) (z.snd (h s)))
        fun z => ∑ a, (mu z.fst a - m a) ^ 2 / (2 * v a) + ∑ r, ze z.fst r ^ 2 / 2 + ∑ g, (ta z.fst g - t g) ^ 2 / (2 * w g) +
          ∑ g, (z.snd g - t' g) ^ 2 / (2 * w' g) := by
  have hD := MdlHierScatter.desc X Z grp (Sum.elim m (Sum.elim (fun _ => 0) t)) (var_pos v0 w0)
  rw [← prior_eq] at hD
  exact ⟨_, diag_hier one_pos le_rfl zero_le_one, noise hD (by rw [prior_eq]; exact Ge.of_temp (temp_nprior _ _)) (pred_growth X Z grp)
    h y u0 t' w0'⟩

end noise

end parts

section example_logistic

variable {S K J : Type*} [Fintype S] [Fintype K] [Fintype J] (a : S → K → ℝ) (g : S → J) (y : S → ℝ) (t : ℝ) {r : ℝ}

/-- The loss of the hierarchical logistic regression whose parameters all have standard normal priors. The coefficient of the covariate `k` in the
group `j` is `μ k + exp (t + r τ k) z (j, k)`. -/
noncomputable def lloss (r : ℝ) (s : S) (x : Par K (J × K) K) : ℝ :=
  log (1 + exp (-(y s * ∑ k, a s k * (mu x k + exp (r * ta x k + t) * ze x (g s, k)))))

/-- **Hierarchical logistic regression in standardized parameters**, an example of part (iii) in rescaled and shifted coordinates. -/
theorem logistic_standard (r0 : 0 < r) : ∃ F, Post F 1 (lloss a g y t r) fun x : Par K (J × K) K => ‖x‖ ^ 2 / 2 := by
  classical
  obtain ⟨F, hF, P⟩ := noncentered a (fun s (i : J × K) => if i.1 = g s then a s i.2 else 0) Prod.snd (fun s => logistic (y s))
    (fun s => (likelihoods (ι := Unit)).2.1 (y s)) (fun _ => 0) (v := fun _ => 1) (fun _ => one_pos) (fun _ => t) (w := fun _ => r ^ 2)
    (fun _ => by positivity) le_rfl
  obtain ⟨F', P'⟩ := P.rescale hF (q := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => r))
    (by rintro (k | j | k); exacts [one_pos, one_pos, r0]) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => t))
  refine ⟨F', ?_⟩
  convert P' using 1
  · funext s x
    simp only [lloss, MdlHier.pred, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [sum_ite_eq', mem_univ, if_true, mul_add, sum_add_distrib, mu, ze, ta, Sum.elim_inl, Sum.elim_inr, one_mul, add_zero]
  · funext x
    have e2 : ∀ k : K, (r * x.ofLp (.inr (.inr k))) ^ 2 / (2 * r ^ 2) = x.ofLp (.inr (.inr k)) ^ 2 / 2 := fun k => by field_simp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_sum_type, mu, ze, ta, Sum.elim_inl, Sum.elim_inr, one_mul, add_zero, sub_zero, mul_one, add_sub_cancel_right, e2,
      ← sum_div]
    ring

/-- **Algorithm 2 for the hierarchical logistic regression in standardized parameters.** -/
theorem logistic_works (r0 : 0 < r) {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace (I → S)]
    [MeasurableSingletonClass ((I → S) × (I → S))] {ν : Measure ((I → S) × (I → S))} [IsProbabilityMeasure ν] {p : S → ℝ} (p0 : ∀ s, 0 < p s)
    (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card I) (hν : ∀ b, ν.real {b} = pp (pr p) b) {γ κ C : ℝ} (γ0 : 0 < γ) (κ0 : 0 < κ) (C0 : 0 < C)
    (z₀ : Par K (J × K) K × Par K (J × K) K) :
    Works.{v} (fun x : Par K (J × K) K => 1 + ∑ s, lloss a g y t r s x + ‖x‖ ^ 2 / 2) (fun x => ‖x‖ ^ 2) p
      (score (fun x => ‖x‖ ^ 2 / 2) (lloss a g y t r) p) ν γ κ (radius C) z₀ := by
  obtain ⟨F, P⟩ := logistic_standard a g y t r0
  exact P.works p0 p1 hN hν γ0 κ0 C0 z₀

end example_logistic

end RTS.MdlNetRun
