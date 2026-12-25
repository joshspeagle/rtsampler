import RTS.Collapse.IsotropicNoise.ManifoldUniqueness

/-!
# The bracket condition for the isotropic limit in every dimension (paper: remark after `prop:collapse`)

The fields are written on `E × E` and evaluated on the phase space. `field e (x, u) = (0, P_u e)` are the noise
directions and `ray c s (x, u) = (u, c P_u s(x))` is the ray tracer. In dimension `k ≥ 2` the noise fields, their
brackets with the ray field and one sum of second brackets span the tangent space at every point.
-/

open MeasureTheory Real Finset VectorField
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoBracket

open Sampler AnisoKick AnisoGenerator AnisoInvariance AnisoUnique

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The noise field in the direction `e`. -/
noncomputable def field (e : E) (z : E × E) : E × E := (0, proj z.2 e)

/-- The ray tracer as a vector field. -/
noncomputable def ray (c : ℝ) (s : E → E) (z : E × E) : E × E := (z.2, c • proj z.2 (s z.1))

/-- The first bracket. -/
noncomputable def one (c : ℝ) (s : E → E) (e : E) (z : E × E) : E × E :=
  (proj z.2 e, c • (⟪z.2, e⟫ • s z.1 - ⟪z.2, s z.1⟫ • e))

theorem hasFDerivAt_field (e : E) (z : E × E) : HasFDerivAt (field e)
    ((0 : E × E →L[ℝ] E).prod (-(⟪z.2, e⟫ • ContinuousLinearMap.snd ℝ E E +
      ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)).smulRight z.2))) z := by
  have h1 : HasFDerivAt (fun z : E × E => ⟪z.2, e⟫) ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)) z := by
    have := ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt (x := z)
    refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact real_inner_comm _ _
  have h2 := (h1.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).const_sub e
  exact (hasFDerivAt_const (0 : E) z).prodMk h2

theorem fderiv_field (e : E) (z w : E × E) :
    fderiv ℝ (field e) z w = (0, -(⟪z.2, e⟫ • w.2 + ⟪w.2, e⟫ • z.2)) := by
  rw [(hasFDerivAt_field e z).fderiv]
  change ((0 : E), -(⟪z.2, e⟫ • w.2 + ⟪e, w.2⟫ • z.2)) = _
  rw [real_inner_comm w.2 e]

theorem fderiv_ray (c : ℝ) {s : E → E} (hs : Differentiable ℝ s) (z : E × E) (w : E) :
    fderiv ℝ (ray c s) z (0, w) = (w, c • -(⟪z.2, s z.1⟫ • w + ⟪w, s z.1⟫ • z.2)) := by
  have h0 : HasFDerivAt (fun z : E × E => s z.1) ((fderiv ℝ s z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    (hs z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).inner ℝ h0
  have h2 := ((h0.sub (h1.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))).const_smul c)
  have h3 : HasFDerivAt (ray c s) _ z := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk h2
  rw [h3.fderiv]
  simp [fderivInnerCLM_apply]

theorem fderiv_one (c : ℝ) {s : E → E} (hs : Differentiable ℝ s) (e : E) (z : E × E) (w : E) :
    fderiv ℝ (one c s e) z (0, w) =
      (-(⟪z.2, e⟫ • w + ⟪w, e⟫ • z.2), c • (⟪w, e⟫ • s z.1 - ⟪w, s z.1⟫ • e)) := by
  have h0 : HasFDerivAt (fun z : E × E => s z.1) ((fderiv ℝ s z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    (hs z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).inner ℝ h0
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).inner ℝ (hasFDerivAt_const e z)
  have h3 := (h2.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).const_sub e
  have h4 := ((h2.smul h0).sub (h1.smul_const e)).const_smul c
  have h5 : HasFDerivAt (one c s e) _ z := h3.prodMk h4
  rw [h5.fderiv]
  simp [fderivInnerCLM_apply]

/-- The bracket of a noise field with the ray field. Its position part is `P_u e`. -/
theorem bracket_one (c : ℝ) {s : E → E} (hs : Differentiable ℝ s) (e : E) :
    lieBracket ℝ (field e) (ray c s) = one c s e := by
  funext z
  rw [lieBracket, field, fderiv_ray c hs, fderiv_field, one, ray]
  ext
  · simp
  · simp only [Prod.snd_sub, proj, inner_sub_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm e (s z.1)]
    module

/-- The second bracket. Its position part is `-(u·e) P_u e - |P_u e|² u`. -/
theorem bracket_two (c : ℝ) {s : E → E} (hs : Differentiable ℝ s) (e : E) (u : Dir E) (x : E) :
    ∃ b, ⟪(u : E), b⟫ = 0 ∧ lieBracket ℝ (field e) (lieBracket ℝ (field e) (ray c s)) (x, u) =
      (-(⟪(u : E), e⟫ • proj (u : E) e + ⟪proj (u : E) e, e⟫ • (u : E)), b) := by
  rw [bracket_one c hs]
  refine ⟨c • (⟪proj (u : E) e, e⟫ • s x - ⟪proj (u : E) e, s x⟫ • e) -
    -(⟪(u : E), e⟫ • (one c s e (x, (u : E))).2 + ⟪(one c s e (x, (u : E))).2, e⟫ • (u : E)), ?_, ?_⟩
  rotate_left
  · rw [lieBracket, field, fderiv_one c hs, fderiv_field]
    exact Prod.ext (sub_zero _) rfl
  · have hu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
    simp only [one, proj, inner_sub_left, inner_sub_right, inner_add_right, inner_neg_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hu, real_inner_comm e (s x), real_inner_comm (u : E) e]
    ring

variable [FiniteDimensional ℝ E]

/-- In dimension `k ≥ 2` the noise fields, the first brackets and the sum of the second brackets span the tangent
space `E × u^⊥` of the phase space at every point. This is the bracket condition of Hörmander's theorem. -/
theorem bracket_span (hk : 2 ≤ Module.finrank ℝ E) (c : ℝ) {s : E → E} (hs : Differentiable ℝ s) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (z : Phase E) (v w : E) (hw : ⟪(z.2 : E), w⟫ = 0) :
    (v, w) ∈ Submodule.span ℝ (Set.range (fun i => field (b i) (up z)) ∪
      Set.range (fun i => lieBracket ℝ (field (b i)) (ray c s) (up z)) ∪
      {∑ i, lieBracket ℝ (field (b i)) (lieBracket ℝ (field (b i)) (ray c s)) (up z)}) := by
  obtain ⟨x, u⟩ := z
  set S := Submodule.span ℝ (Set.range (fun i => field (b i) (up (x, u))) ∪
      Set.range (fun i => lieBracket ℝ (field (b i)) (ray c s) (up (x, u))) ∪
      {∑ i, lieBracket ℝ (field (b i)) (lieBracket ℝ (field (b i)) (ray c s)) (up (x, u))}) with hS
  have hu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
  have pw : ∀ y : E, proj (u : E) y = ∑ i, ⟪b i, y⟫ • proj (u : E) (b i) := fun y => by
    conv_lhs => rw [← b.sum_repr' y]
    simp only [proj, inner_sum, real_inner_smul_right, sum_smul, smul_sub, sum_sub_distrib, mul_smul]
  have s1 : ∀ y : E, ⟪(u : E), y⟫ = 0 → ((0 : E), y) ∈ S := fun y hy => by
    have e1 : ((0 : E), y) = ∑ i, ⟪b i, y⟫ • field (b i) (up (x, u)) := by
      have e2 : y = proj (u : E) y := by rw [proj, hy, zero_smul, sub_zero]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; simp [field]
      · rw [Prod.snd_sum]
        conv_lhs => rw [e2, pw]
        rfl
    rw [e1]
    exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
  have s2 : ∀ y : E, ⟪(u : E), y⟫ = 0 → (y, (0 : E)) ∈ S := fun y hy => by
    obtain ⟨g, hg⟩ : ∃ g, g = ∑ i, ⟪b i, y⟫ • lieBracket ℝ (field (b i)) (ray c s) (up (x, u)) := ⟨_, rfl⟩
    have g1 : g ∈ S := by
      rw [hg]
      exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    have g2 : g.1 = y := by
      rw [hg, Prod.fst_sum]
      have e2 : y = proj (u : E) y := by rw [proj, hy, zero_smul, sub_zero]
      conv_rhs => rw [e2, pw]
      refine sum_congr rfl fun i _ => ?_
      rw [bracket_one c hs]; rfl
    have g3 : ⟪(u : E), g.2⟫ = 0 := by
      rw [hg, Prod.snd_sum, inner_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [bracket_one c hs]
      change ⟪(u : E), ⟪b i, y⟫ • (c • (⟪(u : E), b i⟫ • s x - ⟪(u : E), s x⟫ • b i))⟫ = 0
      simp only [real_inner_smul_right, inner_sub_right]; ring
    have g4 := S.sub_mem g1 (s1 _ g3)
    rwa [show g - ((0 : E), g.2) = (y, (0 : E)) from Prod.ext (by simp [g2]) (by simp)] at g4
  have s3 : ((u : E), (0 : E)) ∈ S := by
    choose β b1 b2 using fun i => bracket_two c hs (b i) u x
    have g1 : ∑ i, lieBracket ℝ (field (b i)) (lieBracket ℝ (field (b i)) (ray c s)) (up (x, u)) ∈ S :=
      Submodule.subset_span (Or.inr rfl)
    have e1 : ∑ i, lieBracket ℝ (field (b i)) (lieBracket ℝ (field (b i)) (ray c s)) (up (x, u)) =
        (-((Module.finrank ℝ E : ℝ) - 1) • (u : E), ∑ i, β i) := by
      have e2 : ∀ i, lieBracket ℝ (field (b i)) (lieBracket ℝ (field (b i)) (ray c s)) (up (x, u)) =
        (-(⟪(u : E), b i⟫ • proj (u : E) (b i) + ⟪proj (u : E) (b i), b i⟫ • (u : E)), β i) := b2
      simp only [e2]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        change ∑ i, -(⟪(u : E), b i⟫ • proj (u : E) (b i) + ⟪proj (u : E) (b i), b i⟫ • (u : E)) = _
        have h1 : ∑ i, ⟪(u : E), b i⟫ • proj (u : E) (b i) = 0 := by
          have := (pw (u : E)).symm
          simp only [real_inner_comm (u : E)] at this
          rw [this, proj, hu, one_smul, sub_self]
        have h2 : ∑ i, ⟪proj (u : E) (b i), b i⟫ = (Module.finrank ℝ E : ℝ) - 1 := by
          have h3 : ∑ i, ⟪(u : E), b i⟫ * ⟪(u : E), b i⟫ = 1 := by
            have := b.sum_inner_mul_inner (u : E) (u : E)
            simp only [real_inner_comm (u : E)] at this
            rw [this, hu]
          have h4 : ∀ i, ⟪proj (u : E) (b i), b i⟫ = 1 - ⟪(u : E), b i⟫ * ⟪(u : E), b i⟫ := fun i => by
            rw [proj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
          simp only [h4]
          rw [sum_sub_distrib, h3]
          simp [Module.finrank_eq_card_basis b.toBasis]
        rw [sum_neg_distrib, sum_add_distrib, h1, ← sum_smul, h2]; module
      · rw [Prod.snd_sum]
    rw [e1] at g1
    have g2 : ⟪(u : E), ∑ i, β i⟫ = 0 := by rw [inner_sum]; exact sum_eq_zero fun i _ => b1 i
    have g3 := S.sub_mem g1 (s1 _ g2)
    have k0 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hk
      linarith
    have g4 := S.smul_mem (-((Module.finrank ℝ E : ℝ) - 1)⁻¹) g3
    convert g4 using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_sub, sub_zero, smul_smul]
      rw [neg_mul_neg, inv_mul_cancel₀ k0, one_smul]
    · simp
  have g5 := S.add_mem (S.add_mem (S.smul_mem ⟪(u : E), v⟫ s3) (s2 (proj (u : E) v) ?_)) (s1 w hw)
  · convert g5 using 1
    refine Prod.ext ?_ ?_
    · simp [proj]
    · simp
  · rw [proj, inner_sub_right, real_inner_smul_right, hu, mul_one, sub_self]

end RTS.AnisoBracket
