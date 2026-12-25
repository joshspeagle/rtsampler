import RTS.Directional.StepRule.StepRuleAverages
import RTS.Cost.Subsampling.GaussianPriorBound

/-!
# The cost of one effective sample in datum-gradients (paper: `thm:cost-law`)

`unit J C w = ⟪C J w, J w⟫ / ⟪w, J w⟫`, with `J = H⁻¹` and the covariance `C` of the score of one datum, is the number of
datum-gradients that one effective sample of `⟪w, x⟫` costs. `attained`: the damped sampler has this cost up to the factor of
the covariance estimate, at every step size and batch size. `needed`: with Gaussian errors no sampler has a smaller cost in any
direction. `worst` and `total` describe the largest cost and the mean cost over coordinates. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Datum-gradients for one effective sample of `⟪w, x⟫`. -/
noncomputable def unit (J C : E →L[ℝ] E) (w : E) : ℝ := ⟪C (J w), J w⟫ / ⟪w, J w⟫

section algebra

variable {H J C : E →L[ℝ] E}

theorem symJ (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (HJ : ∀ x, H (J x) = x) (x y : E) : ⟪J x, y⟫ = ⟪x, J y⟫ := by
  conv_lhs => rw [← HJ y]
  rw [← sH, HJ]

theorem invJ (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) (x : E) : J (H x) = x := by
  by_contra h
  have := posH _ (sub_ne_zero.mpr h)
  rw [map_sub, HJ, sub_self, inner_zero_left] at this
  exact lt_irrefl _ this

theorem posJ (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) {w : E} (hw : w ≠ 0) : 0 < ⟪w, J w⟫ := by
  have h : J w ≠ 0 := fun h => hw (by rw [← HJ w, h, map_zero])
  have := posH _ h
  rwa [HJ] at this

/-- `thm:cost-law`(iii): the cost is at most `κ` in every direction if and only if `C ≤ κ H`. -/
theorem worst (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) {κ : ℝ} :
    (∀ w, w ≠ 0 → unit J C w ≤ κ) ↔ ∀ x, ⟪C x, x⟫ ≤ κ * ⟪H x, x⟫ := by
  refine ⟨fun h x => ?_, fun h w hw => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h1 := posH x hx
      have hw : H x ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at h1; exact lt_irrefl _ h1
      have h2 := h _ hw
      rwa [unit, invJ posH HJ, div_le_iff₀ h1] at h2
  · rw [unit, div_le_iff₀ (posJ posH HJ hw)]
    have := h (J w)
    rwa [HJ] at this

/-- `thm:cost-law`(iii): the costs of `D` uncorrelated coordinates `⟪u i, x⟫` with unit variances add up to `tr (H⁻¹ C)`. -/
theorem total [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) {u : ι → E}
    (hu : ∀ i j, ⟪u i, J (u j)⟫ = if i = j then 1 else 0) (hc : Fintype.card ι = Module.finrank ℝ E) :
    ∑ i, unit J C (u i) = LinearMap.trace ℝ E (J ∘L C : E →L[ℝ] E).toLinearMap := by
  have li : LinearIndependent ℝ fun j => J (u j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun x => ⟪u i, x⟫) hg
    simpa [inner_sum, real_inner_smul_right, hu] using this
  rcases isEmpty_or_nonempty ι with h | h
  · have : Subsingleton E := Module.finrank_zero_iff.mp (by rw [← hc, Fintype.card_eq_zero])
    have e : (J ∘L C : E →L[ℝ] E).toLinearMap = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
    rw [e, map_zero]; simp
  · let b := basisOfLinearIndependentOfCardEqFinrank li hc
    have hb : ∀ j, b j = J (u j) := fun j => by simp [b]
    have hr : ∀ x i, b.repr x i = ⟪u i, x⟫ := fun x i => by
      conv_rhs => rw [← b.sum_repr x]
      simp [inner_sum, real_inner_smul_right, hb, hu]
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hr, hb, unit, hu, if_pos rfl, div_one]
    change _ = ⟪u i, J (C (J (u i)))⟫
    rw [← sJ, real_inner_comm]

/-- In whitened coordinates, `H = 1`, the mean cost over any orthonormal basis is `tr C / D`, the number `σ₁²` of `def:noise`.
-/
theorem mean_white [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) :
    (∑ i, unit (ContinuousLinearMap.id ℝ E) C (b i)) / Fintype.card ι =
        LinearMap.trace ℝ E C.toLinearMap / Module.finrank ℝ E := by
  rw [total (J := ContinuousLinearMap.id ℝ E) (fun _ _ => rfl) (fun i j => by
    change ⟪b i, b j⟫ = _
    exact orthonormal_iff_ite.mp b.orthonormal i j) (Module.finrank_eq_card_basis b.toBasis).symm,
        Module.finrank_eq_card_basis b.toBasis]
  rfl

/-- With isotropic noise `C = σ²` and `H = 1` the cost is `σ²` in every direction. -/
theorem iso (σ2 : ℝ) {w : E} (hw : w ≠ 0) : unit (ContinuousLinearMap.id ℝ E) (σ2 • ContinuousLinearMap.id ℝ E) w = σ2 := by
  have : 0 < ⟪w, w⟫ := by rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.mpr hw; positivity
  change ⟪σ2 • w, w⟫ / ⟪w, w⟫ = σ2
  rw [real_inner_smul_left]; field_simp

end algebra

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The damped sampler -/

section upper

open BatchVar NoiseLimit StepRule

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
variable {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h κ z g : ℝ}

omit [Fintype ι] [DecidableEq J] [Fintype J] in
theorem rem_eq {j C V r : ℝ} (r0 : r ≠ 0) (V0 : V ≠ 0) : j / (r * r * V) * (C * (2 * r)) = 2 * j * C / V / r := by field_simp

/-- `thm:cost-law`(i). A run of `k` steps with batches of `|J|` draws uses `k |J|` datum-gradients. The number of
datum-gradients times the variance of the average of the midpoints, in units of the variance `⟪u, H⁻¹ u⟫` of the target, tends
to the cost `unit` from above, up to the factor of the covariance estimate. It does not depend on the step size `h` or the batch
size. -/
theorem attained (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (g0 : 0 ≤ g) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Zh ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2)
    (hz : ∑ β : J → ι, pr w β * l β ≤ z) (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hq : z + g + zeta J κ z < 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, lin m y x ∂X = 0) →
      (∀ y, ∫ x, lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ u, u ≠ 0 → ∃ C, ∀ k : ℕ, 0 < k →
        unit I (Cv w ξ) u - C / √k ≤ (k * Fintype.card J) * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂NoiseCost.law (pr w)
          (fun β : J → ι => ContinuousLinearMap.id ℝ E -
              (1 / 2 : ℝ) • Zh ξ h β) H (av ξ) m h (X.prod (Measure.dirac 0)) k) / ⟪u, I u⟫ ∧
        (k * Fintype.card J) * (∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂NoiseCost.law (pr w)
          (fun β : J → ι => ContinuousLinearMap.id ℝ E -
              (1 / 2 : ℝ) • Zh ξ h β) H (av ξ) m h (X.prod (Measure.dirac 0)) k) / ⟪u, I u⟫ ≤
          (1 - zeta J κ z / (4 - (z + g)))⁻¹ * unit I (Cv w ξ) u + C / √k := by
  obtain ⟨I, HI, main⟩ := average_cost (J := J) (m := m) w0 w1 hξ hN κ0 z0 g0 l l0 hl hz hκ sH posH h0 hH hq
  refine ⟨I, HI, fun X hX hm hs u hu => ?_⟩
  obtain ⟨C, hC⟩ := main X hX hm hs u
  have V0 := posJ posH HI hu
  have J0 : (0:ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  obtain ⟨V, hV⟩ : ∃ V, V = ⟪u, I u⟫ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⟪Cv w ξ (I u), I u⟫ := ⟨_, rfl⟩
  have cv : ∑ β : J → ι, pr w β * ⟪I u, av ξ β⟫ ^ 2 = σ / Fintype.card J := by
    have := cov (J := J) w1 hξ (by omega) 1 (I u)
    simp only [one_mul] at this
    rw [← this]
    change ⟪(1 ^ 2 / Fintype.card J : ℝ) • Cv w ξ (I u), I u⟫ = _
    rw [real_inner_smul_left, hσ]; ring
  rw [unit, ← hV, ← hσ]
  rw [← hV] at V0
  refine ⟨2 * Fintype.card J * |C| / V, fun k hk => ?_⟩
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have s0 : 0 < √(k:ℝ) := Real.sqrt_pos.mpr k0
  have s1 : 1 ≤ √(k:ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hk
  have ss : √(k:ℝ) * √k = k := Real.mul_self_sqrt k0.le
  have h1 := hC k
  rw [cv] at h1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ x, ⟪u, x.2⟫ ^ 2 ∂NoiseCost.law (pr w) (fun β : J → ι => ContinuousLinearMap.id ℝ E -
      (1 / 2 : ℝ) • Zh ξ h β) H (av ξ) m h
    (X.prod (Measure.dirac 0)) k := ⟨_, rfl⟩
  have e1 : ∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂NoiseCost.law (pr w) (fun β : J → ι => ContinuousLinearMap.id ℝ E -
      (1 / 2 : ℝ) • Zh ξ h β) H (av ξ) m h
      (X.prod (Measure.dirac 0)) k = (k:ℝ)⁻¹ ^ 2 * Y := by
    rw [hY, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right]; ring)
  rw [← hY] at h1
  rw [e1]
  have e2 : (k * Fintype.card J : ℝ) * ((k:ℝ)⁻¹ ^ 2 * Y) / V = Fintype.card J / (k * V) * Y := by field_simp
  have f0 : (0:ℝ) < Fintype.card J / (k * V) := by positivity
  have rem : Fintype.card J / (k * V) * (C * (√k + 1)) ≤ 2 * Fintype.card J * |C| / V / √k := by
    calc _ ≤ Fintype.card J / (k * V) * (|C| * (2 * √k)) := by
          refine mul_le_mul_of_nonneg_left ?_ f0.le
          exact mul_le_mul (le_abs_self C) (by linarith) (by linarith) (abs_nonneg C)
      _ = _ := by rw [← rem_eq s0.ne' V0.ne', ss]
  rw [e2]
  constructor
  · have := mul_le_mul_of_nonneg_left h1.1 f0.le
    have e3 : Fintype.card J / (k * V) * (k * (σ / Fintype.card J) - C * (√k + 1)) = σ / V - Fintype.card J / (k * V) *
        (C * (√k + 1)) := by
      rw [mul_sub]; congr 1; field_simp
    rw [e3] at this
    linarith
  · have := mul_le_mul_of_nonneg_left h1.2 f0.le
    have e3 : Fintype.card J / (k * V) * ((1 - zeta J κ z / (4 - (z + g)))⁻¹ * (k * (σ / Fintype.card J)) + C * (√k + 1)) =
        (1 - zeta J κ z / (4 - (z + g)))⁻¹ * (σ / V) + Fintype.card J / (k * V) * (C * (√k + 1)) := by
      rw [mul_add]; congr 1; field_simp
    rw [e3] at this
    linarith

end upper

/-! ### No sampler does better -/

section lower

open CostSequential CostBayes CostGaussian

variable {W : Type*} [MeasurableSpace W]

/-- `thm:cost-law`(ii). The score errors are Gaussian with covariance `S S*` for each datum-gradient. The sampler chooses points
and batch sizes from its start and the earlier answers, and it stops when it likes. If its final estimate `X` of `⟪w, c⟫` has a
mean squared error of at most `V` for every center `c`, and it uses at most `N` datum-gradients on average, then
`V N ≥ ⟪S S* H⁻¹ w, H⁻¹ w⟫`. -/
theorem needed {H S J : E →L[ℝ] E} (HJ : ∀ x, H (J x) = x) (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) (w : E)
    {μ : Measure W} [IsProbabilityMeasure μ] {rule : ℕ → W × (ℕ → E) → E × ℕ} (mr : ∀ k, Measurable (rule k)) {B : ℕ → ℝ}
    (hB : ∀ n c x ζ, used rule (batchAns H S c) 0 (fun q => (q.2 : ℝ)) n x ζ ≤ B n) {st : ℕ → Set (W × (ℕ → E))}
    (mst : ∀ n, MeasurableSet (st n)) {T : ℕ → W × (ℕ → E) → ℝ} (mT : ∀ n, Measurable (T n)) {X : E → W × (ℕ → ℕ → E) → ℝ}
    (mX : Measurable fun q : E × (W × (ℕ → ℕ → E)) => X q.1 q.2)
    (hX : ∀ n c x ζ, (x, run rule (batchAns H S c) 0 x ζ n) ∈ st n → T n (x, run rule (batchAns H S c) 0 x ζ n) = X c (x, ζ))
    (stop : ∀ c, ∀ᵐ ω : W × (ℕ → ℕ → E) ∂μ.prod (draws (draws (stdGaussian E))), ∀ᶠ n in atTop,
        (ω.1, run rule (batchAns H S c) 0 ω.1 ω.2 n) ∈ st n)
    {V N : ℝ} (h2 : ∀ c, MemLp (fun ω => X c ω - ⟪w, c⟫) 2 (μ.prod (draws (draws (stdGaussian E)))))
    (hV : ∀ c, ∫ ω, (X c ω - ⟪w, c⟫) ^ 2 ∂μ.prod (draws (draws (stdGaussian E))) ≤ V)
    (hN : ∀ c n, ∫ ω : W × (ℕ → ℕ → E), used rule (batchAns H S c) 0 (fun q =>
        (q.2 : ℝ)) n ω.1 ω.2 ∂μ.prod (draws (draws (stdGaussian E))) ≤ N) :
    ⟪S (S.adjoint (J w)), J w⟫ ≤ V * N := by
  obtain ⟨D, hD⟩ : ∃ D, D = draws (draws (stdGaussian E)) := ⟨_, rfl⟩
  have pD : IsProbabilityMeasure D := by rw [hD]; infer_instance
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ‖S.adjoint (J w)‖ ^ 2 := ⟨_, rfl⟩
  have eσ : ⟪S (S.adjoint (J w)), J w⟫ = σ := by
    rw [hσ, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have V0 : 0 ≤ V := (integral_nonneg fun ω => sq_nonneg _).trans (hV 0)
  have N0 : 0 ≤ N := by have := hN 0 0; simpa [used] using this
  have mGb : Measurable fun p : (E × (E × ℕ)) × (ℕ → E) => batchAns H S p.1.1 p.1.2 p.2 :=
    (informed_batch H S (HJ (S (S.adjoint (J w))))).choose_spec.mG
  -- the center `s θ` with a standard Gaussian `θ`
  have key : ∀ s : ℝ, 0 < s → σ ^ 2 ≤ V * (‖J (S (S.adjoint (J w)))‖ ^ 2 / s ^ 2 + σ * N) := fun s s0 => by
    have as := measurePreserving_prodAssoc (stdGaussian E) μ D
    have mc : Measurable fun q : E × (W × (ℕ → ℕ → E)) => (s • q.1, q.2) := by fun_prop
    have mg : Measurable fun q : E × (W × (ℕ → ℕ → E)) => X (s • q.1) q.2 - ⟪w, s • q.1⟫ := (mX.comp mc).sub (by fun_prop)
    have il : Integrable (fun q : E × (W × (ℕ → ℕ → E)) => (X (s • q.1) q.2 - ⟪w, s • q.1⟫) ^ 2)
        ((stdGaussian E).prod (μ.prod D)) := by
      rw [integrable_prod_iff (mg.pow_const 2).aestronglyMeasurable]
      refine ⟨.of_forall fun θ => by rw [hD]; exact (h2 (s • θ)).integrable_sq, ?_⟩
      refine Integrable.mono' (integrable_const V) ?_ (.of_forall fun θ => ?_)
      · exact ((mg.pow_const 2).norm.aestronglyMeasurable).integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp only [Real.norm_of_nonneg (sq_nonneg _)]
        rw [hD]; exact hV _
    have l2 : MemLp (fun q : E × (W × (ℕ → ℕ → E)) => X (s • q.1) q.2 - ⟪w, s • q.1⟫) 2 ((stdGaussian E).prod (μ.prod D)) :=
      (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr il
    have mu : ∀ n, Measurable fun q : E × (W × (ℕ → ℕ → E)) => used rule (batchAns H S (s • q.1)) 0 (fun q =>
        (q.2 : ℝ)) n q.2.1 q.2.2 := fun n =>
      measurable_used (V := E) (G := batchAns H S) mGb (by fun_prop) mr (by fun_prop) (by fun_prop) n fun j _ => by fun_prop
    have h := direction (S := S) HJ sJ w 0 s0 (μ := μ) mr hB mst mT (X := fun ω => X (s • ω.1.1) (ω.1.2, ω.2))
      (fun n ω hn => by simp only [zero_add] at hn ⊢; exact hX n _ _ _ hn) ?_ ?_ (N := N) fun n => ?_
    · simp only [zero_add, ← hD, ← hσ] at h
      have e : ∫ ω : (E × W) × (ℕ → ℕ → E), (X (s • ω.1.1) (ω.1.2, ω.2) - ⟪w, s • ω.1.1⟫) ^ 2 ∂((stdGaussian E).prod μ).prod D ≤
          V := by
        have := as.integral_comp' (g := fun q : E × (W × (ℕ → ℕ → E)) => (X (s • q.1) q.2 - ⟪w, s • q.1⟫) ^ 2)
        refine le_of_eq_of_le this ?_
        rw [integral_prod _ il]
        calc _ ≤ ∫ _θ : E, V ∂stdGaussian E := integral_mono il.integral_prod_left (integrable_const V) fun θ => by
              dsimp only; rw [hD]; exact hV _
          _ = V := by simp
      refine h.trans (mul_le_mul_of_nonneg_right e ?_)
      have : 0 ≤ σ := by rw [hσ]; positivity
      positivity
    · simp only [zero_add, ← hD]
      have hs : ∀ᵐ q : E × (W × (ℕ → ℕ → E)) ∂(stdGaussian E).prod (μ.prod D),
          ∀ᶠ n in atTop, (q.2.1, run rule (batchAns H S (s • q.1)) 0 q.2.1 q.2.2 n) ∈ st n := by
        refine (Measure.ae_prod_iff_ae_ae ?_).mpr (.of_forall fun θ => by rw [hD]; exact stop (s • θ))
        have mf : ∀ n, Measurable fun q : E × (W × (ℕ → ℕ → E)) => (q.2.1, run rule (batchAns H S (s • q.1)) 0 q.2.1 q.2.2 n) :=
            fun n =>
          measurable_snd.fst.prodMk (measurable_run (V := E) (G := batchAns H S) mGb mr (by fun_prop) (by fun_prop) n fun j _ =>
              by fun_prop)
        have es : {q : E × (W × (ℕ → ℕ → E)) | ∀ᶠ n in atTop, (q.2.1,
            run rule (batchAns H S (s • q.1)) 0 q.2.1 q.2.2 n) ∈ st n} =
            ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
              (fun q : E × (W × (ℕ → ℕ → E)) => (q.2.1, run rule (batchAns H S (s • q.1)) 0 q.2.1 q.2.2 n)) ⁻¹' st n := by
          ext q; simp [eventually_atTop]
        rw [es]
        exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => mf n (mst n)
      exact as.quasiMeasurePreserving.ae hs
    · simp only [zero_add, ← hD]
      exact l2.comp_measurePreserving as
    · simp only [zero_add, ← hD]
      have iu : Integrable (fun q : E × (W × (ℕ → ℕ → E)) => used rule (batchAns H S (s • q.1)) 0 (fun q =>
          (q.2 : ℝ)) n q.2.1 q.2.2)
          ((stdGaussian E).prod (μ.prod D)) := by
        refine Integrable.mono' (integrable_const (B n)) (mu n).aestronglyMeasurable (.of_forall fun q => ?_)
        rw [Real.norm_of_nonneg (used_nonneg (fun q => Nat.cast_nonneg _) _ _ _)]
        exact hB _ _ _ _
      have := as.integral_comp' (g := fun q : E × (W × (ℕ → ℕ → E)) => used rule (batchAns H S (s • q.1)) 0 (fun q =>
          (q.2 : ℝ)) n q.2.1 q.2.2)
      refine le_of_eq_of_le this ?_
      rw [integral_prod _ iu]
      calc _ ≤ ∫ _θ : E, N ∂stdGaussian E := integral_mono iu.integral_prod_left (integrable_const N) fun θ => by
            dsimp only; rw [hD]; exact hN _ n
        _ = N := by simp
  -- a flat prior
  rw [eσ]
  have lim : Tendsto (fun s : ℝ => V * (‖J (S (S.adjoint (J w)))‖ ^ 2 / s ^ 2 + σ * N)) atTop (𝓝 (V * (0 + σ * N))) :=
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add_const _).const_mul _
  have h := ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun s hs => key s hs)
  have s0 : 0 ≤ σ := by rw [hσ]; positivity
  rcases s0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : σ * σ ≤ σ * (V * N) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- `thm:cost-law`(ii) in units of the cost: `k` effective samples of `⟪w, x⟫` need at least `k · unit` datum-gradients. -/
theorem needed_unit {H S J : E →L[ℝ] E} (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) {w : E} (hw : w ≠ 0)
    {k N : ℝ} (k0 : 0 < k)
    (h : ⟪S (S.adjoint (J w)), J w⟫ ≤ ⟪w, J w⟫ / k * N) : k * unit J (S ∘L S.adjoint) w ≤ N := by
  have V0 := posJ posH HJ hw
  have h' : ⟪(S ∘L S.adjoint) (J w), J w⟫ ≤ ⟪w, J w⟫ / k * N := h
  rw [unit]
  calc k * (⟪(S ∘L S.adjoint) (J w), J w⟫ / ⟪w, J w⟫) ≤ k * (⟪w, J w⟫ / k * N / ⟪w, J w⟫) := by gcongr
    _ = N := by field_simp

end lower

end RTS.CostLaw
