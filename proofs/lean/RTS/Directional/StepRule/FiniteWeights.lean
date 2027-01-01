import Mathlib

/-!
# Finitely many points with the same means (paper: `thm:rule`, `thm:automatic`)

A theorem about a chain with finitely many errors extends to errors with any law if it uses the law only through the means of finitely many
functions. The reason is Tchakaloff's theorem: for integrable functions `f₁, …, fₖ` there are finitely many points and probabilities with
the same `k` means.

* `mean_mem_hull`: the mean of an integrable random vector with values in a space of finite dimension lies in the convex hull of its values,
  and not only in the closed hull.
* `exists_weights`: **Tchakaloff's theorem** for a space of functions of finite dimension.
-/

open MeasureTheory Finset Set Module

namespace RTS.FiniteWeights

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A convex set in a space of finite dimension that does not contain the origin lies on one side of a hyperplane through the origin. -/
theorem side {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {s : Set F} (hs : Convex ℝ s) (h0 : (0 : F) ∉ s) :
    s = ∅ ∨ ∃ f : F →L[ℝ] ℝ, f ≠ 0 ∧ ∀ x ∈ s, 0 ≤ f x := by
  rcases s.eq_empty_or_nonempty with e | ⟨y, hy⟩
  · exact .inl e
  right
  rcases (interior s).eq_empty_or_nonempty with e | ⟨z, hz⟩
  · -- the set lies in a proper affine subspace
    have ne : affineSpan ℝ s ≠ ⊤ := fun t => by
      have := hs.interior_nonempty_iff_affineSpan_eq_top.mpr t
      rw [e] at this; exact not_nonempty_empty this
    have dir : (affineSpan ℝ s).direction ≠ ⊤ := fun t =>
      ne ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨y, subset_affineSpan ℝ s hy⟩).mp t)
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr dir)
    have c : ∀ x ∈ s, f x = f y := fun x hx => by
      have := hf (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hx) (subset_affineSpan ℝ s hy))
      rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
    have n0 : LinearMap.toContinuousLinearMap f ≠ 0 := fun k => f0 (by simpa using k)
    rcases le_total 0 (f y) with p | p
    · exact ⟨LinearMap.toContinuousLinearMap f, n0, fun x hx => by change 0 ≤ f x; rw [c x hx]; exact p⟩
    · exact ⟨-LinearMap.toContinuousLinearMap f, neg_ne_zero.mpr n0, fun x hx => by change 0 ≤ -f x; rw [c x hx]; linarith⟩
  · obtain ⟨f, f0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hs (fun k => h0 (interior_subset k)) ⟨z, hz⟩
    exact ⟨-f, neg_ne_zero.mpr f0, fun x hx => by simpa using hf x hx⟩

/-- A mean in a space of finite dimension lies in the convex hull of the values. -/
theorem mean_mem_hull [IsProbabilityMeasure P] (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    finrank ℝ F = n → ∀ φ : Ω → F, Integrable φ P → ∫ ω, φ ω ∂P = 0 → (0 : F) ∈ convexHull ℝ (range φ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ _ _ hn φ iφ m0
  by_contra k
  have ne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  rcases side (convex_convexHull ℝ (range φ)) k with e | ⟨f, f0, hf⟩
  · exact (convexHull_nonempty_iff.mpr (range_nonempty φ)).ne_empty e
  -- the functional vanishes almost surely
  have z : ∀ᵐ ω ∂P, f (φ ω) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun ω => hf _ (subset_convexHull ℝ _ ⟨ω, rfl⟩)) (f.integrable_comp iφ)).mp ?_
    rw [f.integral_comp_comm iφ, m0, map_zero]
  obtain ⟨ω₀, h₀⟩ := z.exists
  classical
  let ψ : Ω → LinearMap.ker (f : F →ₗ[ℝ] ℝ) := fun ω => if h : f (φ ω) = 0 then ⟨φ ω, h⟩ else ⟨φ ω₀, h₀⟩
  have e : (fun ω => (ψ ω : F)) =ᵐ[P] φ := z.mono fun ω h => by simp only [ψ, dite_eq_left h]
  obtain ⟨pr, hpr⟩ := (f : F →ₗ[ℝ] ℝ).ker.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have iψ : Integrable ψ P := by
    have := (LinearMap.toContinuousLinearMap pr).integrable_comp (iφ.congr e.symm)
    refine this.congr (.of_forall fun ω => ?_)
    exact LinearMap.congr_fun hpr (ψ ω)
  have mψ : ∫ ω, ψ ω ∂P = 0 := by
    have c := (Submodule.subtypeL (LinearMap.ker (f : F →ₗ[ℝ] ℝ))).integral_comp_comm iψ
    refine Subtype.ext ?_
    change (Submodule.subtypeL _) (∫ ω, ψ ω ∂P) = 0
    rw [← c, ← m0]
    exact integral_congr_ae e
  have lt : finrank ℝ (LinearMap.ker (f : F →ₗ[ℝ] ℝ)) < n := by
    rw [← hn]
    refine Submodule.finrank_lt fun t => f0 ?_
    ext x; have : x ∈ LinearMap.ker (f : F →ₗ[ℝ] ℝ) := by rw [t]; trivial
    exact this
  have := ih _ lt _ rfl ψ iψ mψ
  have im := mem_image_of_mem (Submodule.subtype _) this
  rw [LinearMap.image_convexHull, map_zero] at im
  refine k (convexHull_mono ?_ im)
  rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩
  by_cases h : f (φ ω) = 0
  · exact ⟨ω, by simp [ψ, dite_eq_left h]⟩
  · exact ⟨ω₀, by simp [ψ, dite_eq_right h]⟩

/-- **Finitely many points and weights with the same means** (Tchakaloff's theorem). For every space `W` of finite dimension of
integrable functions there are finitely many points `a i` and probabilities `μ i` such that `∑ i, μ i * f (a i)` is the mean of `f`
for every `f` in `W`. -/
theorem exists_weights [IsProbabilityMeasure P] {W : Submodule ℝ (Ω → ℝ)} (fg : W.FG) (iW : ∀ f ∈ W, Integrable f P) :
    ∃ (n : ℕ) (μ : Fin n → ℝ) (a : Fin n → Ω), (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∀ f ∈ W, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  have is : ∀ j, Integrable (s j) P := fun j => iW _ (hs ▸ Submodule.subset_span ⟨j, rfl⟩)
  have h := mean_mem_hull (P := P) _ (Fin n → ℝ) rfl (fun ω j => s j ω - ∫ τ, s j τ ∂P)
    (Integrable.of_eval fun j => (is j).sub (integrable_const _)) (by
      funext j
      refine (eval_integral (f := fun ω j => s j ω - ∫ τ, s j τ ∂P) (fun j => (is j).sub (integrable_const _)) j).trans ?_
      rw [integral_sub (is j) (integrable_const _)]; simp)
  obtain ⟨κ, _, w, z, w0, w1, hz, hw⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose a ha using hz
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, w ∘ e.symm, a ∘ e.symm, fun i => w0 _, (Equiv.sum_comp e.symm w).trans w1, fun f hf => ?_⟩
  refine (Equiv.sum_comp e.symm fun i => w i * f (a i)).trans ?_
  rw [← hs] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    have := congrFun hw j
    simp only [← ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, w1, one_mul, Pi.zero_apply] at this
    linarith
  | zero => simp
  | add f g hf hg h1 h2 =>
    rw [← hs] at iW
    simp only [Pi.add_apply, mul_add, sum_add_distrib, h1, h2]
    exact (integral_add (iW f hf) (iW g hg)).symm
  | smul t f _ h1 =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← mul_sum, h1]
    exact (integral_const_mul t f).symm

end RTS.FiniteWeights
