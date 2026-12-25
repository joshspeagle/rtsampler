import RTS.Optimality.BoundAttained.AttainedQuestions
import RTS.Optimality.BoundAttained.AttainedConstantPositive
import RTS.Optimality.BoundAttained.AttainedAverages
import RTS.Optimality.LowerBound.BoundEveryNoiseLevel

/-!
# Algorithm 2 with normal errors is locally minimax (paper: `thm:optimal`)

The score of one datum at the point `x` has a normal error with the covariance `σ₁² Σ(x)`, where `Σ(x) = A(x) A(x)ᵀ` and `σ₁² = 2 B γn / h`. The target is
`π ∝ exp (-U)`, and the nearby targets are `π_t ∝ exp (-U - t ψ)` with a smooth function `ψ` of compact support. `m = n h / (2 γn)` is the number `n B` of data
divided by `σ₁²`, and `val U f Σ⁻¹` is the constant of the information bound.
* `attained`: after `n` steps with a small step `h` Algorithm 2 has a mean squared error of at most `(val U f Σ⁻¹ + η) / m` at every target `π_t` with
  `|t| ≤ c / √m`, and its questions follow the target.
* `lower`: every method whose questions follow the target has a mean squared error of at least `(val U f Σ⁻¹ - η) / ((1 + η) m)` at one of these targets.
* `minimax`: both bounds hold for the same `ψ`, the same targets and the same errors.
* `compare`: the largest error of Algorithm 2 at these targets is at most `1 + ρ` times that of any such method.
The proof of the upper bound is in the modules `LamUp`, `LamKit`, `LamStep`, `LamDrift` and `LamNorm`. That of the lower bound is in `OptUnif` and `InfoMain`.
The modules `LamMeth` and `LamMainUsed` show that Algorithm 2 is a method in the sense of the lower bound and that its questions follow the target. Instances
are in `LamEx`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace RTS.LamMain

open LamDefs LamMeth LamMainUsed LamMainVal InfoOracle InfoDirection InfoValue OptField OptUnif HypoBoch
open CutSharp (BD)
open OverDeriv (Cx)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U f ψ : E → ℝ} {s : E → E} {S P A : E → E →L[ℝ] E} {g₀ Λ κ : ℝ}

/-- The information `∇ψ · Σ⁻¹ ∇ψ` of a question at the point `x` about the parameter `t` of the targets `π_t`. -/
noncomputable def gain (P : E → E →L[ℝ] E) (ψ : E → ℝ) (x : E) : ℝ := ⟪gradient ψ x, P x (gradient ψ x)⟫

/-- The information is a smooth function with compact support. -/
theorem gain_cs (C : Cov S P g₀ Λ) (hψ : CS ψ) : CS (gain P ψ) := by
  have g := contDiff_gradient hψ.1
  refine ⟨g.inner ℝ (C.smooth.clm_apply g), HasCompactSupport.intro hψ.2 fun x hx => ?_⟩
  rw [gain, gradient_off hx, inner_zero_left]

variable [MeasurableSpace E] [BorelSpace E]

/-- The mean of `f` at the target `π_t ∝ exp (-U - t ψ)`. -/
noncomputable def mean (U ψ f : E → ℝ) (t : ℝ) : ℝ := ∫ x, f x ∂volume.tilted fun x => -(U x + t * ψ x)

theorem mean_gain : mean U ψ (gain P ψ) 0 = frm U P ψ ψ := by simp only [mean, zero_mul, add_zero]; rfl

/-- **The answers.** The answer to a question with one datum at the point `x` is normal. Its mean is the score `-∇(U + t ψ)(x)` of the target `π_t`, and its
covariance is `σ₁² A(x) A(x)ᵀ`. -/
noncomputable def scores (T : Target U s) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) {σ₁ : ℝ} (σ0 : 0 < σ₁) : Family E :=
  oracle (T.smooth.of_le (by simp)) cψ (cA.const_smul σ₁) (unit_smul σ0 iA)

/-- **The lower bound.** There are a function `ψ` and numbers `c`, `p`, `m₀ > 0` such that every method whose questions follow the target has a mean squared
error of at least `(val U f Σ⁻¹ - η) / ((1 + η) m)` at some target `π_t` with `|t| ≤ c / √m`, at every level `σ₁` of the noise and for every `m ≥ m₀`. -/
theorem lower [Nontrivial E] (T : Target U s) (C : Cov S P g₀ Λ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x))
    (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a) (hf : Cx f) {η : ℝ} (η0 : 0 < η) :
    ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ, ∃ c > 0, ∃ p > 0, ∃ m₀ > 0, ∀ (σ₁ : ℝ) (σ0 : 0 < σ₁) (m : ℝ), m₀ ≤ m → ∀ M : Method.{u, w} E,
      Follows M (scores T cψ cA iA σ0) (gain P ψ) ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p →
        ∃ t, |t| ≤ c / √m ∧ ENNReal.ofReal ((val U f P - η) / ((1 + η) * m)) ≤ M.mse (scores T cψ cA iA σ0) t (mean U ψ f t) := by
  have v0 := val_nonneg (U := U) (f := f) C
  rcases v0.eq_or_lt with z | pos
  · obtain ⟨ψ, hψ, F0⟩ := exists_direction T C
    refine ⟨ψ, hψ, F0, hψ.1.of_le (by simp), 1, one_pos, 1, one_pos, 1, one_pos, fun σ₁ σ0 m hm M _ => ⟨0, by rw [abs_zero]; positivity, ?_⟩⟩
    rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
  · obtain ⟨ψ, a, b, F0, cψ, c, c0, p, p0, m₀, m00, H⟩ := low_uniform.{u, w} T C hf cA iA hA (v := max 0 (val U f P - η)) (le_max_left _ _)
      (max_lt pos (by linarith)) η0.le
    refine ⟨ψ, ⟨a, b⟩, F0, cψ, c, c0, p, p0, m₀, m00, fun σ₁ σ0 m hm M hM => ?_⟩
    obtain ⟨t, ht, k⟩ := H σ₁ σ0 m hm η η0.le le_rfl M hM
    refine ⟨t, ht, (ENNReal.ofReal_le_ofReal ?_).trans k⟩
    have : 0 < m := m00.trans_le hm
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- A mean squared error as an integral with values in `[0, ∞]`. -/
theorem ofReal_mse {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {a : Ω → ℝ} (ha : MemLp a 2 Q) {y m V : ℝ} (m1 : 0 < m)
    (h : m * ∫ o, (a o - y) ^ 2 ∂Q ≤ V) : ∫⁻ o, ENNReal.ofReal ((a o - y) ^ 2) ∂Q ≤ ENNReal.ofReal (V / m) := by
  have i : Integrable (fun o => (a o - y) ^ 2) Q := (ha.sub (memLp_const y)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun o => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ m1, mul_comm]; exact h)

variable {J : Type v} [Fintype J]

/-- **Algorithm 2 attains the constant of the information bound at all nearby targets.** For every `η > 0` there is a friction `Γ > 0` such that the following
holds for all `γn ≥ Γ`, for every direction `ψ`, all numbers `c`, `p > 0` and every start law with a finite mean of `exp (θ |z|²)` for some `θ > 0`. If the
step `h`, `1 / (n h)` and `n h³` are small, then the questions of the algorithm follow the target, and its mean squared error is at most
`(val U f Σ⁻¹ + η) / m` at every target `π_t` with `|t| ≤ c / √m`. The friction `Γ` does not depend on `ψ`, `c`, `p` and the start. -/
theorem attained (T : Target U s) (C : Cov S P g₀ Λ) (bA : BD A) (iA : ∀ x, IsUnit (A x))
    (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (hf : Cx f) {q : ℕ} {A₀ : ℝ}
    (hp : ∀ x, |f x| ≤ A₀ * (1 + ‖x‖ ^ 2) ^ q) (mf : Measurable f) {η : ℝ} (η0 : 0 < η) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn : ℝ, Γ ≤ γn → ∀ (ψ : E → ℝ) (cψ : ContDiff ℝ 1 ψ), CS ψ → 0 < frm U P ψ ψ → ∀ c p : ℝ, 0 ≤ c → 0 < p →
      ∀ (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀], (∃ θ : ℝ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ n : ℕ, 1 ≤ δ * (n * h) → n * h * h ^ 2 ≤ δ →
        ∀ (σ₁ : ℝ) (σ0 : 0 < σ₁), σ₁ ^ 2 = 2 * (2 * Fintype.card J) * γn / h → ∀ m : ℝ, m = n * h / (2 * γn) →
          Follows (alg J h 0 κ n p₀ mf) (scores T cψ bA.1.continuous iA σ0) (gain P ψ) ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p ∧
          ∀ t, |t| ≤ c / √m → (alg J h 0 κ n p₀ mf).mse (scores T cψ bA.1.continuous iA σ0) t (mean U ψ f t) ≤ ENNReal.ofReal ((val U f P + η) / m) := by
  obtain ⟨Γ₁, Γ10, H₁⟩ := LamUp.upper.{u} T C bA hA κ0 hN hf hp η0
  refine ⟨Γ₁, Γ10, fun γn hγ ψ cψ hψ F0 c p c0 p1 p₀ _ hp₀ => ?_⟩
  have cg := gain_cs C hψ
  have bg := bd_compact cg.1 cg.2
  obtain ⟨L, L0, hL⟩ := bg.lip
  obtain ⟨A₁, hA₁⟩ := cg.2.exists_bound_of_continuous cg.1.continuous
  have γ0 : 0 < γn := Γ10.trans_le hγ
  obtain ⟨δ₁, δ10, K₁⟩ := H₁ γn hγ ψ hψ p₀ hp₀ c c0
  obtain ⟨D, D0, δ₂, δ20, K₂⟩ := LamMainRate.rate.{u} T C bA hA κ0 hN (f := gain P ψ) (q := 0) (A₀ := A₁) (cx_compact cg.1 cg.2)
    (fun x => by simpa using hA₁ x) γ0 hψ le_rfl p₀ hp₀
  obtain ⟨δ₃, δ30, C₁, C10, K₃⟩ := LamUp.speed.{u} T C bA hA κ0 hN γ0 hψ p₀ hp₀
  obtain ⟨F, hF⟩ : ∃ F, F = frm U P ψ ψ := ⟨_, rfl⟩
  rw [← hF] at F0 ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = 8 * D * γn / (η * F) ^ 2 + L * C₁ / (η * F) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨min (min δ₁ δ₂) (min δ₃ (p / (K + 1))), by positivity, fun h h0 hh n k₁ k₂ σ₁ σ0 hσ m hm => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (min δ₁ δ₂) (min δ₃ (p / (K + 1))) := ⟨_, rfl⟩
  rw [← hδ] at hh k₁ k₂
  have d1 : δ ≤ δ₁ := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ δ₃ := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ p / (K + 1) := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have δ0 : 0 < δ := h0.trans_le hh
  have n0 : 0 < n := Nat.pos_of_ne_zero fun z => by rw [z] at k₁; norm_num at k₁
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have N1 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have nh : 0 < n * h := by positivity
  have m1 : 0 < m := by rw [hm]; positivity
  have es : (scores T cψ bA.1.continuous iA σ0).s = s := funext fun x => by
    change -gradient U x = s x
    rw [T.gradient_eq, neg_neg]
  have ep : (scores T cψ bA.1.continuous iA σ0).v = gradient ψ := rfl
  have eA : ∀ x, (scores T cψ bA.1.continuous iA σ0).A x = σ₁ • A x := fun x => rfl
  have e1 : √(2 * (2 * Fintype.card J) * γn / h) = σ₁ := by rw [← hσ, sqrt_sq σ0.le]
  have up1 : ∀ t, |t| ≤ c / √m → MemLp (fun o => (∑ i ∈ range n, f (states J h 0 κ σ₁ s (gradient ψ) A t (i + 1) o).1) / n) 2 (alg J h 0 κ n p₀ mf).P ∧
      m * ∫ o, ((∑ i ∈ range n, f (states J h 0 κ σ₁ s (gradient ψ) A t (i + 1) o).1) / n - mean U ψ f t) ^ 2 ∂(alg J h 0 κ n p₀ mf).P ≤ val U f P + η :=
    fun t ht => by
      have k := K₁ h h0 (hh.trans d1) n n0 (k₁.trans (mul_le_mul_of_nonneg_right d1 nh.le)) (k₂.trans d1) t (by rw [← hm]; exact ht)
        (alg J h 0 κ n p₀ mf).P _ _ _ (by rw [e1]; exact run s (gradient ψ) A h 0 κ σ₁ n mf t)
      rw [← hm] at k
      exact k
  have up2 := K₂ h h0 (hh.trans d2) n n0 (k₁.trans (mul_le_mul_of_nonneg_right d2 nh.le)) (k₂.trans d2) 0 (by rw [abs_zero]; positivity)
    (alg J h 0 κ n p₀ mf).P _ _ _ (by rw [e1]; exact run s (gradient ψ) A h 0 κ σ₁ n mf 0)
  have up3 := K₃ h h0 (hh.trans d3) 0 (by rw [abs_zero]; exact zero_le_one) (alg J h 0 κ n p₀ mf).P _ _ _
    (by rw [e1]; exact run s (gradient ψ) A h 0 κ σ₁ n mf 0)
  have eF : ∫ y, gain P ψ y ∂volume.tilted (fun x => -(U x + 0 * ψ x)) = F := by rw [hF]; exact mean_gain
  rw [← hm, eF] at up2
  refine ⟨follows_alg es ep eA (fun x => C.form_nonneg x _) n0 L0 (fun x y => by rw [← Real.norm_eq_abs]; exact hL x y) h0.le F0 η0 m1 (by omega) ?_ up2.1
    up2.2 up3 ?_, fun t ht => ?_⟩
  · rw [hσ, hm]; field_simp
  · have a : 1 / m ≤ 2 * γn * δ := by
      rw [hm, one_div_div, div_le_iff₀ nh]
      nlinarith
    calc 4 * D / (m * (η * F) ^ 2) + L * h * C₁ / (η * F) = 4 * D / (η * F) ^ 2 * (1 / m) + L * C₁ / (η * F) * h := by field_simp
      _ ≤ 4 * D / (η * F) ^ 2 * (2 * γn * δ) + L * C₁ / (η * F) * δ := by gcongr
      _ = K * δ := by rw [hK]; ring
      _ ≤ K * (p / (K + 1)) := mul_le_mul_of_nonneg_left d4 K0
      _ ≤ p := by rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  · obtain ⟨a, b⟩ := up1 t ht
    exact (mse_eq (J := J) (h := h) (γ := 0) (κ := κ) (n := n) (p₀ := p₀) (mf := mf) (t := t) es ep eA (mean U ψ f t)).trans_le
      (ofReal_mse (Ω := (alg J h 0 κ n p₀ mf).W × (ℕ → E)) a m1 b)

/-- **The statement that Algorithm 2 is locally minimax.** The errors of the scores of single data are normal with the covariance `σ₁² Σ(x)`,
`σ₁² = 2 B γn / h`, where `B = 2 |J|` is the size of a batch. There are a smooth function `ψ` with compact support and numbers `c`, `p`, `Γ > 0` such that the
following holds for every friction `γn ≥ Γ` of the noise and every start law with a finite mean of `exp (θ |z|²)` for some `θ > 0`. Let the step `h`, `1 / (n h)`
and `n h³` be small, and let `m = n h / (2 γn)`. This is the number `n B` of data divided by `σ₁²`. Let `𝒱 = val U f Σ⁻¹`.
* The questions of Algorithm 2 follow the target, and its mean squared error is at most `(𝒱 + η) / m` at every target `π_t ∝ exp (-U - t ψ)` with
  `|t| ≤ c / √m`.
* Every method whose questions follow the target in the same sense has a mean squared error of at least `(𝒱 - η) / ((1 + η) m)` at one of these targets. -/
def LocalMinimax (J : Type v) [Fintype J] (κ : ℝ) (T : Target U s) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (P : E → E →L[ℝ] E) (mf : Measurable f)
    (η : ℝ) : Prop :=
  ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ, ∃ c > 0, ∃ p > 0, ∃ Γ > 0, ∀ γn : ℝ, Γ ≤ γn →
    ∀ (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀], (∃ θ : ℝ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ n : ℕ, 1 ≤ δ * (n * h) →
      n * h * h ^ 2 ≤ δ → ∀ (σ₁ : ℝ) (σ0 : 0 < σ₁), σ₁ ^ 2 = 2 * (2 * Fintype.card J) * γn / h → ∀ m : ℝ, m = n * h / (2 * γn) →
        (Follows (alg J h 0 κ n p₀ mf) (scores T cψ cA iA σ0) (gain P ψ) ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p ∧
          ∀ t, |t| ≤ c / √m → (alg J h 0 κ n p₀ mf).mse (scores T cψ cA iA σ0) t (mean U ψ f t) ≤ ENNReal.ofReal ((val U f P + η) / m)) ∧
        ∀ M : Method.{u, w} E, Follows M (scores T cψ cA iA σ0) (gain P ψ) ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p →
          ∃ t, |t| ≤ c / √m ∧ ENNReal.ofReal ((val U f P - η) / ((1 + η) * m)) ≤ M.mse (scores T cψ cA iA σ0) t (mean U ψ f t)

/-- **Algorithm 2 is locally minimax.** The target is in class (b), the covariance `Σ(x) = A(x) A(x)ᵀ` of the errors is at least `g₀ > 0`, and `A` has bounded
derivatives. Each half of the batch has at least two data. The function `f` has polynomial growth, and its derivatives grow at most exponentially. Then the
two bounds of `LocalMinimax` hold for every `η > 0`. -/
theorem minimax [Nontrivial E] (T : Target U s) (C : Cov S P g₀ Λ) (bA : BD A) (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (hf : Cx f) {q : ℕ} {A₀ : ℝ} (hp : ∀ x, |f x| ≤ A₀ * (1 + ‖x‖ ^ 2) ^ q) {η : ℝ} (η0 : 0 < η) :
    LocalMinimax.{u, v, w} J κ T bA.1.continuous (root_unit C hA) P hf.1.continuous.measurable η := by
  obtain ⟨ψ, hψ, F0, cψ, c, c0, p, p0, m₀, m00, H⟩ := lower.{u, w} T C bA.1.continuous (root_unit C hA) hA hf η0
  obtain ⟨Γ, Γ0, K⟩ := attained (J := J) T C bA (root_unit C hA) hA κ0 hN hf hp hf.1.continuous.measurable η0
  refine ⟨ψ, hψ, F0, cψ, c, c0, p, p0, Γ, Γ0, fun γn hγ p₀ _ hp₀ => ?_⟩
  have γ0 : 0 < γn := lt_of_lt_of_le Γ0 hγ
  obtain ⟨δ, δ0, hδ⟩ := K γn hγ ψ cψ hψ F0 c p c0.le p0 p₀ hp₀
  refine ⟨min δ (1 / (2 * γn * m₀)), by positivity, fun h h0 hh n k₁ k₂ σ₁ σ0 hσ m hm => ?_⟩
  have nh : 0 ≤ n * h := by positivity
  refine ⟨hδ h h0 (hh.trans (min_le_left _ _)) n (k₁.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) nh)) (k₂.trans (min_le_left _ _)) σ₁ σ0 hσ m hm,
    H σ₁ σ0 m ?_⟩
  have k := k₁.trans (mul_le_mul_of_nonneg_right (min_le_right δ (1 / (2 * γn * m₀))) nh)
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul] at k
  rw [hm, le_div_iff₀ (by positivity)]
  linarith

/-- **The largest error of Algorithm 2 on the nearby targets is at most `1 + ρ` times that of any other method.** Let `f` not be constant. For every `ρ > 0`
there are `η ∈ (0, 1]` and `ψ`, `c`, `p`, `Γ` as in `minimax` such that the questions of Algorithm 2 follow the target, and for every method with this property
there is a target `π_t` with `|t| ≤ c / √m` such that at all of these targets the mean squared error of Algorithm 2 is at most `1 + ρ` times the mean squared
error of the method at `π_t`. In particular no such method is better than Algorithm 2 by more than the factor `1 + ρ` at all of these targets. -/
theorem compare [Nontrivial E] (T : Target U s) (C : Cov S P g₀ Λ) (bA : BD A) (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (hf : Cx f) (nc : ∃ x y, f x ≠ f y) {q : ℕ} {A₀ : ℝ} (hp : ∀ x, |f x| ≤ A₀ * (1 + ‖x‖ ^ 2) ^ q) {ρ : ℝ}
    (ρ0 : 0 < ρ) :
    ∃ η > 0, η ≤ 1 ∧ ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ ∃ cψ : ContDiff ℝ 1 ψ, ∃ c > 0, ∃ p > 0, ∃ Γ > 0, ∀ γn : ℝ, Γ ≤ γn →
      ∀ (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀], (∃ θ : ℝ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ n : ℕ, 1 ≤ δ * (n * h) →
        n * h * h ^ 2 ≤ δ → ∀ (σ₁ : ℝ) (σ0 : 0 < σ₁), σ₁ ^ 2 = 2 * (2 * Fintype.card J) * γn / h → ∀ m : ℝ, m = n * h / (2 * γn) →
          Follows (alg J h 0 κ n p₀ hf.1.continuous.measurable) (scores T cψ bA.1.continuous (root_unit C hA) σ0) (gain P ψ)
            ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p ∧
          ∀ M : Method.{u, w} E, Follows M (scores T cψ bA.1.continuous (root_unit C hA) σ0) (gain P ψ) ((1 + η) * (m * σ₁ ^ 2 * frm U P ψ ψ)) p →
            ∃ t, |t| ≤ c / √m ∧ ∀ t', |t'| ≤ c / √m →
              (alg J h 0 κ n p₀ hf.1.continuous.measurable).mse (scores T cψ bA.1.continuous (root_unit C hA) σ0) t' (mean U ψ f t') ≤
                ENNReal.ofReal (1 + ρ) * M.mse (scores T cψ bA.1.continuous (root_unit C hA) σ0) t (mean U ψ f t) := by
  have v0 := val_pos T C hf nc
  obtain ⟨V, hV⟩ : ∃ V, V = val U f P := ⟨_, rfl⟩
  rw [← hV] at v0
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (ρ * V / (3 + V + ρ)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have η2 : η * (3 + V + ρ) ≤ ρ * V := by
    rw [← le_div_iff₀ (by positivity), hη]; exact min_le_right _ _
  obtain ⟨ψ, hψ, F0, cψ, c, c0, p, p0, Γ, Γ0, H⟩ := minimax.{u, v, w} (J := J) T C bA hA κ0 hN hf hp η0
  refine ⟨η, η0, η1, ψ, hψ, F0, cψ, c, c0, p, p0, Γ, Γ0, fun γn hγ p₀ _ hp₀ => ?_⟩
  have γ0 : 0 < γn := lt_of_lt_of_le Γ0 hγ
  obtain ⟨δ, δ0, K⟩ := H γn hγ p₀ hp₀
  refine ⟨δ, δ0, fun h h0 hh n k₁ k₂ σ₁ σ0 hσ m hm => ?_⟩
  obtain ⟨⟨a, b⟩, l⟩ := K h h0 hh n k₁ k₂ σ₁ σ0 hσ m hm
  refine ⟨a, fun M hM => ?_⟩
  obtain ⟨t, ht, k⟩ := l M hM
  refine ⟨t, ht, fun t' ht' => (b t' ht').trans (le_trans ?_ (mul_le_mul_right k _))⟩
  have n1 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with z | z
    · rw [z] at k₁; norm_num at k₁
    · exact_mod_cast z
  have m1 : 0 < m := by rw [hm]; positivity
  rw [← hV, ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_div_iff₀ m1 (by positivity)]
  have : (V + η) * (1 + η) ≤ (1 + ρ) * (V - η) := by nlinarith
  nlinarith

end RTS.LamMain
