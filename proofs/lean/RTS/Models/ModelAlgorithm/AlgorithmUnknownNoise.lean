import RTS.Models.ModelAlgorithm.AlgorithmModelExamples
import RTS.Models.Posteriors.UnknownNoiseRegression
import RTS.Models.Posteriors.HierarchicalUnknownNoise
import RTS.Models.Posteriors.HierarchicalHalfNormal

/-!
# Algorithm 2 for models with unknown noise levels (paper: `thm:models`)

More instances of the theorem with the explicit check. In `noisy` the observations are normal, and the logarithms of their noise levels
are parameters with normal priors. The statement covers every statistical model that satisfies `MdlNetSigma.Desc`. `regression` is
the case of a neural network, and `mixed` is the case of a hierarchical linear model. In `half` the scales of a hierarchical model have
half-normal priors.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlRunNoise

open MdlDefs MdlNetBase MdlNetAct MdlNetLoss MdlNetPrior MdlHierField MdlNetSigma CutSharp BatchVar MdlRunMain MdlRunRadius
  MdlRunGrow MdlRunEx

universe v

section growth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u : ℝ}

/-- The inverse of the variance `u + exp (2 τ)`. -/
theorem inv_growth (u0 : 0 ≤ u) (τ : Z →L[ℝ] ℝ) : Ge fun z => (u + exp (2 * τ z))⁻¹ := by
  rcases u0.eq_or_lt with rfl | u1
  · refine (congrArg Ge (funext fun z => ?_)).mp (Ge.exp ((-2 : ℝ) • τ))
    rw [zero_add, ← exp_neg]
    congr 1
    simp
  · exact (Ge.of_temp (temp_inv u1)).lin τ

/-- The logarithm of the variance `u + exp (2 τ)`. -/
theorem log_growth (u0 : 0 ≤ u) (τ : Z →L[ℝ] ℝ) : Ge fun z => log (u + exp (2 * τ z)) := by
  rcases u0.eq_or_lt with rfl | u1
  · refine (congrArg Ge (funext fun z => ?_)).mp (Ge.of_temp ((2 : ℝ) • τ).hasTemperateGrowth)
    rw [zero_add, log_exp]
    simp
  · exact (Ge.of_temp (temp_log u1)).lin τ

/-- The loss of an observation with the mean `η` and the variance `u + exp (2 τ)`. -/
theorem loss_growth (u0 : 0 ≤ u) (y : ℝ) {η : Z → ℝ} (hη : Ge η) (τ : Z →L[ℝ] ℝ) : Ge fun z => loss u y (η z) (τ z) := by
  have h1 := hη.add (Ge.const (-y))
  refine (congrArg Ge (funext fun z => ?_)).mp
    (((h1.mul h1).mul ((inv_growth u0 τ).mul (Ge.const 2⁻¹))).add ((log_growth u0 τ).mul (Ge.const 2⁻¹)))
  rw [loss, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end growth

variable {J : Type*} [Fintype J] [DecidableEq J] {S : Type*} [Fintype S] [MeasurableSpace (J → S)]
  [MeasurableSingletonClass ((J → S) × (J → S))] {ν : Measure ((J → S) × (J → S))} [IsProbabilityMeasure ν]
  {p : S → ℝ} (p0 : ∀ s, 0 < p s) (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr p) b)
  {γ κ K : ℝ} (γ0 : 0 < γ) (κ0 : 0 < κ) (K0 : 0 < K) {H : Type*} [Fintype H]
include p0 p1 hN hν γ0 κ0 K0

/-- **Unknown noise levels.** The observation `y s` is normal with the mean `η s x` and the variance `u s + exp (2 λ (h s))`, where the
number `u s ≥ 0` is known. The logarithms of the noise levels have the priors `λ g ~ N(t g, w g)`. The means `η s` and the part `R` of the
prior satisfy the conditions `MdlNetSigma.Desc`, and their derivatives grow at most exponentially. -/
theorem noisy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : E → E} {R : E → ℝ} {η : S → E → ℝ} (hD : Desc F R η) (eR : Ge R) (eη : ∀ s, Ge (η s)) (h : S → H) (y : S → ℝ) {u : S → ℝ}
    (u0 : ∀ s, 0 ≤ u s) (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ z₀ : WithLp 2 (E × EuclideanSpace ℝ H) × WithLp 2 (E × EuclideanSpace ℝ H),
      Works.{v} (fun z : WithLp 2 (E × EuclideanSpace ℝ H) => c + ∑ s, loss (u s) (y s) (η s z.fst) (z.snd (h s)) +
        (R z.fst + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))) (fun z => ‖z‖ ^ 2) p
        (score (fun z => R z.fst + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g)) (fun s z => loss (u s) (y s) (η s z.fst) (z.snd (h s))) p)
        ν γ κ (radius K) z₀ := by
  obtain ⟨c₁, H₁⟩ := MdlNetSigma.model hD h y u0 t w0
  obtain ⟨c₂, r, r0, H₂⟩ := lower hD h y u0 t w0
  refine ⟨max c₁ c₂, fun c hc z₀ => ?_⟩
  obtain ⟨hM, sm⟩ := H₁ c ((le_max_left _ _).trans hc)
  have low := H₂ c ((le_max_right _ _).trans hc)
  refine posterior hM (c := c) (fun z => rfl) sm ?_ (fun s => ?_) r0 (C := 0) (fun z => by linarith [low z]) p0 p1 hN hν γ0 κ0 K0 z₀
  · exact (eR.lin (fstL 2 ℝ E (EuclideanSpace ℝ H))).add ((Ge.of_temp (temp_nprior t w)).lin (sndL 2 ℝ E (EuclideanSpace ℝ H)))
  · exact loss_growth (u0 s) (y s) ((eη s).lin (fstL 2 ℝ E (EuclideanSpace ℝ H)))
      ((EuclideanSpace.proj (h s) : EuclideanSpace ℝ H →L[ℝ] ℝ).comp (sndL 2 ℝ E (EuclideanSpace ℝ H)))

/-- **Regression with a neural network and unknown noise levels.** The network has `l` hidden layers of any widths. The observation `y s`
of the output unit `o s` for the input `x s` is normal with the variance `u s + exp (2 λ (h s))`. The weights and biases have the
priors `N(m i, a i)`. -/
theorem regression {ι : ℕ → Type*} {l : ℕ} [∀ k, Fintype (ι k)] {σ : ℝ → ℝ} {b : ℝ} (hσ : Act σ b) (x : S → ι 0 → ℝ)
    (o : S → ι (l + 1)) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s) (m : MdlNet.Wts ι l → ℝ) {a : MdlNet.Wts ι l → ℝ}
    (a0 : ∀ i, 0 < a i) (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ z₀ : WithLp 2 (EuclideanSpace ℝ (MdlNet.Wts ι l) × EuclideanSpace ℝ H) ×
        WithLp 2 (EuclideanSpace ℝ (MdlNet.Wts ι l) × EuclideanSpace ℝ H),
      Works.{v} (fun z : WithLp 2 (EuclideanSpace ℝ (MdlNet.Wts ι l) × EuclideanSpace ℝ H) =>
        c + ∑ s, loss (u s) (y s) (MdlNet.net σ z.fst (x s) (o s)) (z.snd (h s)) +
          (∑ i, (z.fst i - m i) ^ 2 / (2 * a i) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))) (fun z => ‖z‖ ^ 2) p
        (score (fun z => ∑ i, (z.fst i - m i) ^ 2 / (2 * a i) + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))
          (fun s z => loss (u s) (y s) (MdlNet.net σ z.fst (x s) (o s)) (z.snd (h s))) p) ν γ κ (radius K) z₀ := by
  refine noisy p0 p1 hN hν γ0 κ0 K0 (MdlNetNoise.network_desc hσ x o m a0 one_pos le_rfl) (Ge.of_temp (temp_nprior m a)) (fun s => ?_)
    h y u0 t w0
  have q := MdlNetLayer.out_temp (N := MdlNet.full ι l) (l := l) hσ.temperate (x s)
  simp only [MdlNet.net_eq] at q
  exact Ge.temp (MdlNetMore.temp_proj (o s)) (Ge.of_temp q)

section hierarchical

variable {A R G : Type*} [Fintype A] [Fintype R] [Fintype G]

/-- **Hierarchical linear models with unknown noise levels**, that is linear mixed models. The observation `y s` is normal with the mean
`∑ a, X s a μ a + ∑ r, Z s r e^{τ (grp r)} z r` and the variance `u s + exp (2 λ (h s))`. The priors are `μ a ~ N(m a, a' a)`, `z r ~ N(0, 1)`,
`τ g ~ N(t g, w g)` and `λ g ~ N(t' g, w' g)`. -/
theorem mixed (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) (h : S → H) (y : S → ℝ) {u : S → ℝ} (u0 : ∀ s, 0 ≤ u s) (m : A → ℝ)
    {a' : A → ℝ} (a0 : ∀ a, 0 < a' a) (t : G → ℝ) {w : G → ℝ} (w0 : ∀ g, 0 < w g) (t' : H → ℝ) {w' : H → ℝ} (w0' : ∀ g, 0 < w' g) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ z₀ : WithLp 2 (Par A R G × EuclideanSpace ℝ H) × WithLp 2 (Par A R G × EuclideanSpace ℝ H),
      Works.{v} (fun x : WithLp 2 (Par A R G × EuclideanSpace ℝ H) =>
        c + ∑ s, loss (u s) (y s) (MdlHier.pred X Z grp s x.fst) (x.snd (h s)) +
          (∑ a, (mu x.fst a - m a) ^ 2 / (2 * a' a) + ∑ r, ze x.fst r ^ 2 / 2 + ∑ g, (ta x.fst g - t g) ^ 2 / (2 * w g) +
            ∑ g, (x.snd g - t' g) ^ 2 / (2 * w' g))) (fun x => ‖x‖ ^ 2) p
        (score (fun x => ∑ a, (mu x.fst a - m a) ^ 2 / (2 * a' a) + ∑ r, ze x.fst r ^ 2 / 2 + ∑ g, (ta x.fst g - t g) ^ 2 / (2 * w g) +
            ∑ g, (x.snd g - t' g) ^ 2 / (2 * w' g))
          (fun s x => loss (u s) (y s) (MdlHier.pred X Z grp s x.fst) (x.snd (h s))) p) ν γ κ (radius K) z₀ := by
  have V0 : ∀ j, 0 < (Sum.elim a' (Sum.elim (fun _ => 1) w) : A ⊕ R ⊕ G → ℝ) j := by rintro (a | r | g); exacts [a0 a, one_pos, w0 g]
  have e : ∀ x : Par A R G, ∑ a, (mu x a - m a) ^ 2 / (2 * a' a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, (ta x g - t g) ^ 2 / (2 * w g) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) t)) (Sum.elim a' (Sum.elim (fun _ => 1) w)) x := fun x => by
    rw [nprior_par]; simp only [sub_zero, mul_one]
  simp only [e]
  exact noisy p0 p1 hN hν γ0 κ0 K0 (MdlHierScatter.desc X Z grp _ V0) (Ge.of_temp (temp_nprior _ _)) (pred_growth X Z grp) h y u0 t' w0'

/-- **Hierarchical models with half-normal priors on the scales.** The data point `s` has the predictor
`∑ a, X s a μ a + ∑ r, Z s r λ (grp r) z r` and the loss `ℓ s`, which grows at most polynomially in the predictor. The priors are
`μ a ~ N(m a, a' a)`, `z r ~ N(0, 1)` and `λ g ~ N(0, w g)`, and the scale of the group `g` is `|λ g|`. -/
theorem half (X : S → A → ℝ) (Z : S → R → ℝ) (grp : R → G) {ℓ : S → ℝ → ℝ} (hℓ : ∀ s, Loss (ℓ s)) (qℓ : ∀ s, Poly (ℓ s)) (m : A → ℝ)
    {a' : A → ℝ} (a0 : ∀ a, 0 < a' a) {w : G → ℝ} (w0 : ∀ g, 0 < w g) {c : ℝ} (c1 : 1 ≤ c) (z₀ : Par A R G × Par A R G) :
    Works.{v} (fun x : Par A R G => c + ∑ s, ℓ s (MdlHierHalf.pred X Z grp s x) +
      (∑ a, (mu x a - m a) ^ 2 / (2 * a' a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, MdlHierHalf.la x g ^ 2 / (2 * w g))) (fun x => ‖x‖ ^ 2) p
      (score (fun x => ∑ a, (mu x a - m a) ^ 2 / (2 * a' a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, MdlHierHalf.la x g ^ 2 / (2 * w g))
        (fun s x => ℓ s (MdlHierHalf.pred X Z grp s x)) p) ν γ κ (radius K) z₀ := by
  obtain ⟨⟨ε, ε0, hM⟩, sm⟩ := MdlHierHalf.model X Z grp hℓ m a0 w0 c1
  have V0 : ∀ j, 0 < (Sum.elim a' (Sum.elim (fun _ => 1) w) : A ⊕ R ⊕ G → ℝ) j := by rintro (a | r | g); exacts [a0 a, one_pos, w0 g]
  have e : (fun x : Par A R G => ∑ a, (mu x a - m a) ^ 2 / (2 * a' a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, MdlHierHalf.la x g ^ 2 / (2 * w g)) =
      nprior (Sum.elim m (Sum.elim (fun _ => 0) fun _ => 0)) (Sum.elim a' (Sum.elim (fun _ => 1) w)) := funext fun x => by
    rw [nprior_par]; simp only [sub_zero, mul_one]; rfl
  obtain ⟨ρ, C, ρ0, -, low, -⟩ := nprior_desc (Sum.elim m (Sum.elim (fun _ => 0) fun _ => 0)) V0
  have eR : Ge fun x : Par A R G =>
      ∑ a, (mu x a - m a) ^ 2 / (2 * a' a) + ∑ r, ze x r ^ 2 / 2 + ∑ g, MdlHierHalf.la x g ^ 2 / (2 * w g) := by
    rw [e]; exact Ge.of_temp (temp_nprior _ _)
  refine posterior (hM ε ε0 le_rfl) (c := c) (fun x => rfl) sm eR
    (fun s => Ge.temp ((qℓ s).temp (hℓ s)) (Ge.of_temp (MdlHierHalf.pred_temp X Z grp s))) ρ0 (C := C) (fun x => ?_) p0 p1 hN hν γ0 κ0 K0 z₀
  have h1 := low x
  rw [← congrFun e x] at h1
  have : 0 ≤ ∑ s, ℓ s (MdlHierHalf.pred X Z grp s x) := sum_nonneg fun s _ => (hℓ s).nonneg _
  linarith

end hierarchical

end RTS.MdlRunNoise
