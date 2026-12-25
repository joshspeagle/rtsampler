import RTS.LargeData.Logistic.LogisticLargeData

/-!
# Logistic regression with independent data (paper: `thm:large-data`, examples)

`BigLogit.Overlap` is a condition on the data set. Here the data are independent draws from one law `ρ` of pairs of features and labels. If the features are bounded and every
hyperplane through the origin puts a set of positive probability on the wrong side, then almost surely the first `N` data overlap with one constant `δ` for all large `N`.

* `Pop`: the assumptions on the law of one datum.
* `Pop.of_both`: they hold if both labels are possible for almost all features and no hyperplane through the origin contains almost all features.
* `Pop.margin`: the mean margin on the wrong side is at least `2 δ |u|`.
* `overlap`: the statement about the data sets. `design` is the consequence for the assumptions `BigLogit.Design`.
* `coin`, `coin_pop`, `sequence_ex`: an example in every dimension, a vector of an orthonormal basis and a label, both uniform and independent.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.BigLogitIid

open BigLogit

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The law of one datum** `(a, y)`: the features are bounded by `A`, the labels are `±1`, and for every `u ≠ 0` the datum lies with positive probability on the wrong side of
the hyperplane orthogonal to `u`. -/
structure Pop (ρ : Measure (E × ℝ)) (A : ℝ) : Prop where
  feat : ∀ᵐ q ∂ρ, ‖q.1‖ ≤ A
  label : ∀ᵐ q ∂ρ, q.2 = 1 ∨ q.2 = -1
  wrong : ∀ u : E, u ≠ 0 → 0 < ρ {q | q.2 * ⟪q.1, u⟫ < 0}

/-- **A sufficient condition.** Both labels have positive probability on every set of features that has positive probability, and no hyperplane through the origin contains
almost all features. -/
theorem Pop.of_both [SecondCountableTopology E] {ρ : Measure (E × ℝ)} {A : ℝ} (feat : ∀ᵐ q ∂ρ, ‖q.1‖ ≤ A) (label : ∀ᵐ q ∂ρ, q.2 = 1 ∨ q.2 = -1)
    (both : ∀ S : Set E, MeasurableSet S → 0 < ρ (S ×ˢ univ) → 0 < ρ (S ×ˢ {1}) ∧ 0 < ρ (S ×ˢ {-1})) (span : ∀ u : E, u ≠ 0 → 0 < ρ {q | ⟪q.1, u⟫ ≠ 0}) :
    Pop ρ A := by
  refine ⟨feat, label, fun u hu => ?_⟩
  have m1 : MeasurableSet {x : E | 0 < ⟪x, u⟫} := measurableSet_lt measurable_const (by fun_prop)
  have m2 : MeasurableSet {x : E | ⟪x, u⟫ < 0} := measurableSet_lt (by fun_prop) measurable_const
  have h : 0 < ρ ({x : E | 0 < ⟪x, u⟫} ×ˢ univ) ∨ 0 < ρ ({x : E | ⟪x, u⟫ < 0} ×ˢ univ) := by
    by_contra! h
    refine (span u hu).ne' (measure_mono_null (t := {x : E | 0 < ⟪x, u⟫} ×ˢ univ ∪ {x : E | ⟪x, u⟫ < 0} ×ˢ univ) (fun q hq => ?_)
      (measure_union_null (nonpos_iff_eq_zero.1 h.1) (nonpos_iff_eq_zero.1 h.2)))
    rcases lt_or_gt_of_ne (show ⟪q.1, u⟫ ≠ 0 from hq) with h' | h'
    · exact Or.inr ⟨h', mem_univ _⟩
    · exact Or.inl ⟨h', mem_univ _⟩
  rcases h with h | h
  · refine (both _ m1 h).2.trans_le (measure_mono fun q hq => ?_)
    have h1 : 0 < ⟪q.1, u⟫ := hq.1
    have h2 : q.2 = -1 := hq.2
    change q.2 * ⟪q.1, u⟫ < 0
    rw [h2]; linarith
  · refine (both _ m2 h).1.trans_le (measure_mono fun q hq => ?_)
    have h1 : ⟪q.1, u⟫ < 0 := hq.1
    have h2 : q.2 = 1 := hq.2
    change q.2 * ⟪q.1, u⟫ < 0
    rw [h2]; linarith

/-- The margin of a datum on the wrong side. -/
noncomputable def wm (u : E) (q : E × ℝ) : ℝ := max 0 (-(q.2 * ⟪q.1, u⟫))

omit [MeasurableSpace E] [BorelSpace E] in
theorem wm_nonneg (u : E) (q : E × ℝ) : 0 ≤ wm u q := le_max_left _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem wm_smul {t : ℝ} (t0 : 0 ≤ t) (u : E) (q : E × ℝ) : wm (t • u) q = t * wm u q := by
  rw [wm, wm, inner_smul_right, mul_max_of_nonneg _ _ t0, mul_zero]; congr 1; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem wm_lip {A : ℝ} {q : E × ℝ} (h1 : ‖q.1‖ ≤ A) (h2 : q.2 = 1 ∨ q.2 = -1) (u v : E) : |wm u q - wm v q| ≤ A * ‖u - v‖ := by
  have h3 : |q.2| = 1 := by rcases h2 with h | h <;> rw [h] <;> simp
  rw [wm, wm, max_comm, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show -(q.2 * ⟪q.1, u⟫) - -(q.2 * ⟪q.1, v⟫) = -(q.2 * ⟪q.1, u - v⟫) by rw [inner_sub_right]; ring, abs_neg, abs_mul, h3, one_mul]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

omit [MeasurableSpace E] [BorelSpace E] in
theorem wm_zero (q : E × ℝ) : wm 0 q = 0 := by simp [wm]

variable [FiniteDimensional ℝ E]

theorem wm_meas (u : E) : Measurable (wm u) := by unfold wm; fun_prop

theorem Pop.integrable {ρ : Measure (E × ℝ)} [IsProbabilityMeasure ρ] {A : ℝ} (P : Pop ρ A) (u : E) : Integrable (wm u) ρ := by
  refine (integrable_const (A * ‖u‖)).mono' (wm_meas u).aestronglyMeasurable ?_
  filter_upwards [P.feat, P.label] with q h1 h2
  have h := wm_lip h1 h2 u 0
  rwa [wm_zero, sub_zero, sub_zero] at h

/-- **The mean margin on the wrong side** is at least a positive multiple of `|u|`. -/
theorem Pop.margin {ρ : Measure (E × ℝ)} [IsProbabilityMeasure ρ] {A : ℝ} (P : Pop ρ A) : ∃ δ, 0 < δ ∧ ∀ u : E, ‖u‖ = 1 → 2 * δ ≤ ∫ q, wm u q ∂ρ := by
  have pos : ∀ u : E, u ≠ 0 → 0 < ∫ q, wm u q ∂ρ := fun u hu => by
    rw [integral_pos_iff_support_of_nonneg (wm_nonneg u) (P.integrable u)]
    refine (P.wrong u hu).trans_le (measure_mono fun q hq => ?_)
    have h : q.2 * ⟪q.1, u⟫ < 0 := hq
    exact (lt_max_of_lt_right (by linarith : 0 < -(q.2 * ⟪q.1, u⟫))).ne'
  have cont : Continuous fun u : E => ∫ q, wm u q ∂ρ := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖A‖₊) fun u v => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, coe_nnnorm, ← integral_sub (P.integrable u) (P.integrable v), ← norm_eq_abs]
    have h : ∀ᵐ q ∂ρ, ‖wm u q - wm v q‖ ≤ ‖A‖ * ‖u - v‖ := by
      filter_upwards [P.feat, P.label] with q h1 h2
      exact (wm_lip h1 h2 u v).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _))
    simpa using norm_integral_le_of_norm_le_const h
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    have : u ∈ Metric.sphere (0 : E) 1 := by simpa using hu
    rw [h] at this; exact this.elim
  · obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h cont.continuousOn
    have v0 : v ≠ 0 := by rintro rfl; simp at hv
    refine ⟨(∫ q, wm v q ∂ρ) / 2, half_pos (pos v v0), fun u hu => ?_⟩
    have := hm (show u ∈ Metric.sphere (0 : E) 1 by simpa using hu)
    simp only [mem_setOf_eq] at this
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : ℕ → Ω → E × ℝ}

/-- **Independent data overlap.** The data `X i` are independent and have the law `ρ`. There is one `δ > 0` such that almost surely the first `N` data overlap with the constant
`δ` for all large `N`. The features of all data are bounded by `A`, and the labels are `±1`. -/
theorem overlap {ρ : Measure (E × ℝ)} [IsProbabilityMeasure ρ] {A : ℝ} (P : Pop ρ A) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X Q)
    (law : ∀ i, Q.map (X i) = ρ) : ∃ δ, 0 < δ ∧ ∀ᵐ ω ∂Q, (∀ i, ‖(X i ω).1‖ ≤ A) ∧ (∀ i, (X i ω).2 = 1 ∨ (X i ω).2 = -1) ∧
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Overlap (fun i : Fin N => (X i ω).1) (fun i : Fin N => (X i ω).2) δ := by
  obtain ⟨δ, δ0, hδ⟩ := P.margin
  refine ⟨δ, δ0, ?_⟩
  have η0 : 0 < δ / (2 * (|A| + 1)) := by positivity
  obtain ⟨t, ts, tf, cov⟩ := (isCompact_sphere (0 : E) 1).finite_cover_balls η0
  have b1 : ∀ᵐ ω ∂Q, ∀ i, ‖(X i ω).1‖ ≤ A := ae_all_iff.2 fun i => by
    have h := P.feat; rw [← law i] at h; exact ae_of_ae_map (mX i).aemeasurable h
  have b2 : ∀ᵐ ω ∂Q, ∀ i, (X i ω).2 = 1 ∨ (X i ω).2 = -1 := ae_all_iff.2 fun i => by
    have h := P.label; rw [← law i] at h; exact ae_of_ae_map (mX i).aemeasurable h
  have sl : ∀ v ∈ t, ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => (∑ i ∈ range n, wm v (X i ω)) / n) atTop (𝓝 (∫ q, wm v q ∂ρ)) := fun v _ => by
    have i0 : Integrable (wm v) (Q.map (X 0)) := by rw [law]; exact P.integrable v
    have h := strong_law_ae_real (μ := Q) (fun i ω => wm v (X i ω)) (i0.comp_measurable (mX 0))
      (fun i j hij => (ind.indepFun hij).comp (wm_meas v) (wm_meas v))
      (fun i => (⟨(mX i).aemeasurable, (mX 0).aemeasurable, by rw [law, law]⟩ : IdentDistrib (X i) (X 0) Q Q).comp (wm_meas v))
    have e : ∫ ω, wm v (X 0 ω) ∂Q = ∫ q, wm v q ∂ρ := by
      rw [← law 0, integral_map (mX 0).aemeasurable (wm_meas v).aestronglyMeasurable]
    rwa [e] at h
  have sl' := (ae_ball_iff tf.countable).2 sl
  filter_upwards [b1, b2, sl'] with ω h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  have ev : ∀ᶠ n : ℕ in atTop, ∀ v ∈ t, 3 / 2 * δ ≤ (∑ i ∈ range n, wm v (X i ω)) / n := (eventually_all_finite tf).2 fun v hv => by
    have hv1 : ‖v‖ = 1 := by simpa using ts hv
    exact (h3 v hv).eventually_const_le (by linarith [hδ v hv1])
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  refine ⟨max N₀ 1, fun N hN u => ?_⟩
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have N0 : (0 : ℝ) < N := by linarith
  have e : ∀ u : E, ∑ i : Fin N, max 0 (-((X i ω).2 * ⟪(X i ω).1, u⟫)) = ∑ i ∈ range N, wm u (X i ω) := fun u =>
    Fin.sum_univ_eq_sum_range (fun i => wm u (X i ω)) N
  rw [e, Fintype.card_fin]
  -- unit vectors
  have unit : ∀ w : E, ‖w‖ = 1 → N * δ ≤ ∑ i ∈ range N, wm w (X i ω) := fun w hw => by
    have hw' : w ∈ ⋃ x ∈ t, Metric.ball x (δ / (2 * (|A| + 1))) := cov (by simpa using hw)
    simp only [mem_iUnion, exists_prop, Metric.mem_ball, dist_eq_norm] at hw'
    obtain ⟨v, hv, hvw⟩ := hw'
    have k1 := hN₀ N ((le_max_left _ _).trans hN) v hv
    rw [le_div_iff₀ N0] at k1
    have k2 : ∑ i ∈ range N, wm v (X i ω) - ∑ i ∈ range N, wm w (X i ω) ≤ N * (δ / 2) := by
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ _i ∈ range N, δ / 2 := sum_le_sum fun i _ => by
            have k3 := (le_abs_self _).trans (wm_lip (h1 i) (h2 i) v w)
            refine k3.trans ?_
            rw [norm_sub_rev]
            calc A * ‖w - v‖ ≤ (|A| + 1) * (δ / (2 * (|A| + 1))) := mul_le_mul (by linarith [le_abs_self A]) hvw.le (norm_nonneg _) (by positivity)
              _ = δ / 2 := by field_simp
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    linarith
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, mul_zero, mul_zero]; exact sum_nonneg fun i _ => wm_nonneg _ _
  · have u0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hw : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ u0.ne']
    have k := unit _ hw
    have e2 : ∀ i, wm u (X i ω) = ‖u‖ * wm (‖u‖⁻¹ • u) (X i ω) := fun i => by
      rw [← wm_smul u0.le, smul_smul, mul_inv_cancel₀ u0.ne', one_smul]
    simp only [e2]
    rw [← mul_sum]
    calc (N : ℝ) * (δ * ‖u‖) = ‖u‖ * (N * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k u0.le

/-- **Independent data satisfy the assumptions** of the theorem on large data sets. There are constants `A'` and `lam` such that almost surely for all large `N` and every prior
precision `0 ≤ τ ≤ τ₁` the posterior of the first `N` data has a mode `m` for which `Design` holds with `A'` and `lam`. -/
theorem design {ρ : Measure (E × ℝ)} [IsProbabilityMeasure ρ] {A : ℝ} (P : Pop ρ A) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X Q)
    (law : ∀ i, Q.map (X i) = ρ) (τ₁ : ℝ) : ∃ A' lam : ℝ, 0 < lam ∧ ∀ᵐ ω ∂Q, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ τ, 0 ≤ τ → τ ≤ τ₁ →
      ∃ m, Design (fun i : Fin N => (X i ω).1) (fun i : Fin N => (X i ω).2) τ m A' lam := by
  obtain ⟨δ, δ0, h⟩ := overlap P mX ind law
  refine ⟨max (max 1 A) (max τ₁ (log 2 / δ)), δ ^ 2, by positivity, ?_⟩
  filter_upwards [h] with ω hω
  obtain ⟨h1, h2, N₀, h3⟩ := hω
  refine ⟨max N₀ 1, fun N hN τ τ0 hτ => ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, (le_max_right _ _).trans hN⟩⟩
  exact design_of_overlap δ0 ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (fun i => (h1 i).trans ((le_max_right _ _).trans (le_max_left _ _))) (fun i => h2 i) τ0 (hτ.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (h3 N ((le_max_left _ _).trans hN))

/-! ### An example -/

/-- **An example of the law of one datum**: a vector of an orthonormal basis and a label, both uniform and independent. -/
noncomputable def coin {D : ℕ} (b : OrthonormalBasis (Fin D) ℝ E) : Measure (E × ℝ) :=
  (uniformOn (univ : Set (Fin D × Bool))).map fun i => (b i.1, if i.2 then 1 else -1)

theorem coin_pop {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) : IsProbabilityMeasure (coin b) ∧ Pop (coin b) 1 := by
  have : Nonempty (Fin D) := ⟨⟨0, D1⟩⟩
  have mf : Measurable fun i : Fin D × Bool => (b i.1, if i.2 then (1 : ℝ) else -1) := .of_discrete
  refine ⟨by unfold coin; infer_instance, ⟨?_, ?_, fun u hu => ?_⟩⟩
  · exact (ae_map_iff mf.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2 (ae_of_all _ fun i => (b.orthonormal.1 i.1).le)
  · refine (ae_map_iff mf.aemeasurable ((measurable_snd (measurableSet_singleton 1)).union (measurable_snd (measurableSet_singleton (-1))))).2 (ae_of_all _ fun i => ?_)
    by_cases h : i.2 <;> simp [h]
  · obtain ⟨j, hj⟩ : ∃ j, ⟪b j, u⟫ ≠ 0 := by
      by_contra! h
      exact hu (by rw [← b.sum_repr' u]; exact sum_eq_zero fun j _ => by rw [h j, zero_smul])
    rw [coin, map_apply mf (measurableSet_lt (by fun_prop) measurable_const), pos_iff_ne_zero, Ne, uniformOn_eq_zero_iff finite_univ, Set.univ_inter]
    refine Nonempty.ne_empty ⟨(j, decide (⟪b j, u⟫ < 0)), ?_⟩
    change (if decide (⟪b j, u⟫ < 0) = true then (1 : ℝ) else -1) * ⟪b j, u⟫ < 0
    rcases lt_or_gt_of_ne hj with h | h
    · simpa [h] using h
    · simp [not_lt.2 h.le, h]

/-- **The assumptions of `overlap` and `design` can hold** in every dimension: there is a sequence of independent data with the law `coin b`. -/
theorem sequence_ex {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {D : ℕ} (D1 : 1 ≤ D) (b : OrthonormalBasis (Fin D) ℝ E) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (X : ℕ → Ω → E × ℝ),
    IsProbabilityMeasure Q ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X Q ∧ ∀ i, Q.map (X i) = coin b := by
  have := (coin_pop D1 b).1
  obtain ⟨Ω, m, Q, X, h1, h2, h3, h4⟩ := exists_iid ℕ (coin b)
  exact ⟨Ω, m, Q, X, h4, h1, h3, fun i => (h2 i).map_eq⟩

end RTS.BigLogitIid
