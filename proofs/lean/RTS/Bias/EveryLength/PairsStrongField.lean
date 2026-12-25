import RTS.Bias.EveryLength.RaysStrongField
import RTS.Dynamics.Step.NoisyStep

/-!
# Two trajectories in a strong field cover an open set (paper: `thm:every-length`, far points)

The field `F` is `K`-Lipschitz and the trajectories have the length `T`. At a point `x` with a large `λ = |F x|` let `e = F x / λ`, let `f` be a unit vector orthogonal to `e`, and
`u₁ = c e + s f` with `s = 1/200`. The first direction is varied along the circle through `e` and `f`, the second one around `e` in the directions orthogonal to `e`. The derivative of
the end point is close to `λ⁻¹ A` with `A a = a + (e·a) w`, `w = c f - (1 + s/2) e`, which has the inverse `λ (b + (2/s) (e·b) w)`.

* `nrm_strict`: the normalized vector `u + P a` has the strict derivative `P` at `a = 0`, if `P` maps to the orthogonal complement of `u`.
* `pair`: the end point of two trajectories, as a function of `a`, is close to an invertible linear map.
-/

open Real Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

namespace RTS.OntoPair

open Sampler FlowMap NoisyStep OntoRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized vector `u + P a` has the strict derivative `P` at `0`. -/
theorem nrm_strict (u : Dir E) (P : E →L[ℝ] E) (hP : ∀ a, ⟪(u : E), P a⟫ = 0) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ ρ > 0, ∀ a ∈ closedBall (0 : E) ρ, ∀ a' ∈ closedBall (0 : E) ρ, ‖(nrm u (u + P a) : E) - nrm u (u + P a') - P (a - a')‖ ≤ θ * ‖a - a'‖ := by
  have ne : ∀ a, (u : E) + P a ≠ 0 := fun a h => by
    have h1 : ⟪(u : E), u + P a⟫ = 1 := by rw [inner_add_right, hP, real_inner_self_eq_norm_sq, norm_dir]; norm_num
    rw [h, inner_zero_right] at h1
    exact zero_ne_one h1
  have h1 : HasStrictFDerivAt (fun a => (u : E) + P a) P 0 := P.hasStrictFDerivAt.const_add _
  have h2 : HasStrictFDerivAt (fun a => ‖(u : E) + P a‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    have h := (hasStrictFDerivAt_norm_sq ((u : E) + P 0)).comp (0 : E) h1
    refine h.congr_fderiv ?_
    ext a
    simp [hP]
  have h3 : HasStrictDerivAt (fun y : ℝ => (√y)⁻¹) (-((√1) ^ 2)⁻¹ * (1 / (2 * √1))) 1 :=
    (hasStrictDerivAt_inv (by simp : (√1 : ℝ) ≠ 0)).comp 1 (hasStrictDerivAt_sqrt one_ne_zero)
  have h4 : HasStrictFDerivAt (fun a => (√(‖(u : E) + P a‖ ^ 2))⁻¹) (0 : E →L[ℝ] ℝ) 0 := by
    exact (h3.comp_hasStrictFDerivAt_of_eq (0 : E) h2 (by simp)).congr_fderiv (by simp)
  have h5 : HasStrictFDerivAt (fun a => (√(‖(u : E) + P a‖ ^ 2))⁻¹ • ((u : E) + P a)) P 0 := by
    refine (h4.fun_smul h1).congr_fderiv ?_
    ext a
    simp
  obtain ⟨s, hs, ap⟩ := h5.approximates_deriv_on_nhds (c := ⟨θ, θ0.le⟩) (Or.inr θ0)
  obtain ⟨ρ, ρ0, hρ⟩ := nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨ρ, ρ0, fun a ha a' ha' => ?_⟩
  have h : ‖(√(‖(u : E) + P a‖ ^ 2))⁻¹ • ((u : E) + P a) - (√(‖(u : E) + P a'‖ ^ 2))⁻¹ • ((u : E) + P a') - P (a - a')‖ ≤ θ * ‖a - a'‖ := ap a (hρ ha) a' (hρ ha')
  rw [nrm_coe (ne a), nrm_coe (ne a')]
  rwa [sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _)] at h

/-- **Two trajectories in a strong field.** Where the `K`-Lipschitz field `F` is large, the end point of two trajectories of length `T`, as a function of a `D`-dimensional
variation `a` of the two directions, differs from an invertible linear map only by a small Lipschitz error. -/
theorem pair [FiniteDimensional ℝ E] (hD : 2 ≤ Module.finrank ℝ E) {F : E → E} {K T : ℝ} (hF : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖) (K0 : 0 ≤ K) (T0 : 0 < T) :
    ∃ lam₁ : ℝ, ∀ x, lam₁ ≤ ‖F x‖ → ∃ (u₁ u₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (Λ : E ≃L[ℝ] E) (ρ : ℝ) (κ : ℝ≥0), 0 < ρ ∧ κ * ‖(Λ.symm : E →L[ℝ] E)‖₊ < 1 ∧
      ApproximatesLinearOn (fun a : E => (flow F T ((flow F T (x, nrm u₁ (u₁ + P₁ a))).1, nrm u₂ (u₂ + P₂ a))).1) (Λ : E →L[ℝ] E) (closedBall 0 ρ) κ := by
  have lF : LocallyLipschitz F := (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K K0]; exact hF x y).locallyLipschitz
  obtain ⟨C, lam₀, C0, l1, H⟩ := step hF K0 T0 (r := 1 / 100) (by norm_num) (by norm_num)
  refine ⟨max lam₀ (100000 * C), fun x hx => ?_⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = ‖F x‖ := ⟨_, rfl⟩
  rw [← hlam] at hx
  have l0 : lam₀ ≤ lam := (le_max_left _ _).trans hx
  have l2 : 100000 * C ≤ lam := (le_max_right _ _).trans hx
  have lp : 0 < lam := by linarith
  have θ1 : C / lam ≤ 1 / 100000 := by rw [div_le_iff₀ lp]; linarith
  have Fne : F x ≠ 0 := norm_pos_iff.mp (by rw [← hlam]; exact lp)
  obtain ⟨e, he⟩ : ∃ e : Dir E, F x = lam • (e : E) := ⟨⟨lam⁻¹ • F x, by simp [norm_smul, hlam, Fne]⟩, by simp [smul_smul, lp.ne']⟩
  have ne : ‖(e : E)‖ = 1 := norm_dir e
  have ee : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ne]; norm_num
  obtain ⟨f, nf, ef, -⟩ := exists_normal hD (e : E) e
  have ff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, nf]; norm_num
  have fe : ⟪f, (e : E)⟫ = 0 := by rw [real_inner_comm]; exact ef
  -- the first direction
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(1 - (1 / 200) ^ 2) := ⟨_, rfl⟩
  have c2 : c ^ 2 = 1 - (1 / 200) ^ 2 := by rw [hc, sq_sqrt (by norm_num)]
  have c0 : 0 ≤ c := by rw [hc]; exact sqrt_nonneg _
  have c1 : c ≤ 1 := by nlinarith
  have c3 : 1 - (1 / 200) ^ 2 ≤ c := by nlinarith
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Dir E, (u₁ : E) = c • (e : E) + (1 / 200 : ℝ) • f := by
    refine ⟨⟨c • (e : E) + (1 / 200 : ℝ) • f, ?_⟩, rfl⟩
    have h : ‖c • (e : E) + (1 / 200 : ℝ) • f‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ee, ef, fe, ff, conj_trivial]
      linarith
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have u₁e : ‖(u₁ : E) - e‖ ≤ 8 / 1000 := by
    have h1 := inner_near ne (norm_dir u₁)
    have h2 : ⟪(e : E), (u₁ : E)⟫ = c := by rw [hu₁, inner_add_right, inner_smul_right, inner_smul_right, ee, ef]; ring
    rw [h2] at h1
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith
  -- the variations of the directions
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : E, t₁ = c • f - (1 / 200 : ℝ) • (e : E) := ⟨_, rfl⟩
  have nt₁ : ‖t₁‖ = 1 := by
    have h : ‖t₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ht₁]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ee, ef, fe, ff, conj_trivial]
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : E →L[ℝ] E, ∀ a, P₁ a = ⟪(e : E), a⟫ • t₁ := ⟨(innerSL ℝ (e : E)).smulRight t₁, fun a => by simp⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : E →L[ℝ] E, ∀ a, P₂ a = tang a e := ⟨ContinuousLinearMap.id ℝ E - (innerSL ℝ (e : E)).smulRight (e : E), fun a => by simp [tang]⟩
  have o₁ : ∀ a, ⟪(u₁ : E), P₁ a⟫ = 0 := fun a => by
    rw [hP₁, hu₁, ht₁]
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, ee, ef, fe, ff, conj_trivial]
    ring
  have o₂ : ∀ a, ⟪(e : E), P₂ a⟫ = 0 := fun a => by rw [hP₂, inner_tang, ne]; ring
  have b₁ : ∀ a, ‖P₁ a‖ ≤ ‖a‖ := fun a => by
    rw [hP₁, norm_smul, nt₁, mul_one]
    exact (abs_real_inner_le_norm _ _).trans (by rw [ne, one_mul])
  have b₂ : ∀ a, ‖P₂ a‖ ≤ ‖a‖ := fun a => by rw [hP₂]; exact norm_tang_le a ne
  -- the linear map and its inverse
  obtain ⟨w, hw⟩ : ∃ w : E, w = c • f - (1 + 1 / 400 : ℝ) • (e : E) := ⟨_, rfl⟩
  have ew : ⟪(e : E), w⟫ = -(1 + 1 / 400) := by rw [hw, inner_sub_right, inner_smul_right, inner_smul_right, ee, ef]; ring
  have nw : ‖w‖ ≤ 2 + 1 / 400 := by
    rw [hw]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, nf, ne, Real.norm_of_nonneg c0, Real.norm_of_nonneg (by norm_num)]
    linarith
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, ∀ a, A a = a + ⟪(e : E), a⟫ • w := ⟨ContinuousLinearMap.id ℝ E + (innerSL ℝ (e : E)).smulRight w, fun a => by simp⟩
  obtain ⟨A', hA'⟩ : ∃ A' : E →L[ℝ] E, ∀ b, A' b = b + (400 * ⟪(e : E), b⟫) • w :=
    ⟨ContinuousLinearMap.id ℝ E + (400 : ℝ) • (innerSL ℝ (e : E)).smulRight w, fun a => by simp [smul_smul]⟩
  have hl : Function.LeftInverse ⇑(lam • A' : E →L[ℝ] E) ⇑(lam⁻¹ • A : E →L[ℝ] E) := fun a => by
    rw [smul_apply, smul_apply, map_smul, smul_smul, mul_inv_cancel₀ lp.ne', one_smul, hA', hA, inner_add_right, inner_smul_right, ew]
    module
  have hr : Function.RightInverse ⇑(lam • A' : E →L[ℝ] E) ⇑(lam⁻¹ • A : E →L[ℝ] E) := fun b => by
    rw [smul_apply, smul_apply, map_smul, smul_smul, inv_mul_cancel₀ lp.ne', one_smul, hA, hA', inner_add_right, inner_smul_right, ew]
    module
  have nA' : ‖lam • A'‖ ≤ lam * 802 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [smul_apply, norm_smul, Real.norm_of_nonneg lp.le, mul_assoc]
    gcongr
    rw [hA']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 400), Real.norm_eq_abs]
    have h1 : |⟪(e : E), b⟫| ≤ ‖b‖ := (abs_real_inner_le_norm _ _).trans (by rw [ne, one_mul])
    calc ‖b‖ + 400 * |⟪(e : E), b⟫| * ‖w‖ ≤ ‖b‖ + 400 * ‖b‖ * (2 + 1 / 400) := by gcongr
      _ = _ := by ring
  have balA : ∀ v, bal (e : E) (P₁ v + P₂ v) = A v := fun v => by
    rw [hP₁, hP₂, hA, ht₁, hw]
    simp only [bal, tang, inner_add_right, inner_sub_right, inner_smul_right, ee, ef]
    module
  -- the directions
  obtain ⟨ρ₁, ρ₁0, S₁⟩ := nrm_strict u₁ P₁ o₁ (θ := 1 / 100000) (by norm_num)
  obtain ⟨ρ₂, ρ₂0, S₂⟩ := nrm_strict e P₂ o₂ (θ := 1 / 100000) (by norm_num)
  have near : ∀ (u : Dir E) (P : E →L[ℝ] E) (ρ : ℝ), (∀ a, ‖P a‖ ≤ ‖a‖) → 0 < ρ →
      (∀ a ∈ closedBall (0 : E) ρ, ∀ a' ∈ closedBall (0 : E) ρ, ‖(nrm u (u + P a) : E) - nrm u (u + P a') - P (a - a')‖ ≤ 1 / 100000 * ‖a - a'‖) →
        ∀ a, ‖a‖ ≤ ρ → ‖a‖ ≤ 1 / 1000 → ‖(nrm u (u + P a) : E) - u‖ ≤ 2 / 1000 := fun u P ρ hP ρ0 hS a h1 h2 => by
    have h3 := hS a (mem_closedBall_zero_iff.mpr h1) 0 (mem_closedBall_self ρ0.le)
    have h4 : (nrm u ((u : E) + P 0) : E) = u := by
      rw [map_zero, add_zero, nrm_coe (norm_pos_iff.mp (by rw [norm_dir]; exact one_pos)), norm_dir, inv_one, one_smul]
    rw [h4, sub_zero] at h3
    calc _ = ‖((nrm u (u + P a) : E) - u - P a) + P a‖ := by congr 1; abel
      _ ≤ 1 / 100000 * ‖a‖ + ‖a‖ := (norm_add_le _ _).trans (add_le_add h3 (hP a))
      _ ≤ _ := by linarith
  refine ⟨u₁, e, P₁, P₂, ContinuousLinearEquiv.ofContinuousLinearMap (lam⁻¹ • A) (lam • A') (ContinuousLinearMap.ext hr) (ContinuousLinearMap.ext hl), min (min ρ₁ ρ₂) (1 / 1000), ⟨7 / 10000 / lam, by positivity⟩,
    by positivity, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    show 7 / 10000 / lam * ‖lam • A'‖ < 1
    calc 7 / 10000 / lam * ‖lam • A'‖ ≤ 7 / 10000 / lam * (lam * 802) := by gcongr
      _ = 7 / 10000 * 802 := by field_simp
      _ < 1 := by norm_num
  intro a ha a' ha'
  have m : ∀ {a : E}, a ∈ closedBall (0 : E) (min (min ρ₁ ρ₂) (1 / 1000)) → ‖a‖ ≤ ρ₁ ∧ ‖a‖ ≤ ρ₂ ∧ ‖a‖ ≤ 1 / 1000 := fun {a} h => by
    rw [mem_closedBall_zero_iff, le_min_iff, le_min_iff] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨m1, m2, m3⟩ := m ha
  obtain ⟨m1', m2', m3'⟩ := m ha'
  have s₁ := S₁ a (mem_closedBall_zero_iff.mpr m1) a' (mem_closedBall_zero_iff.mpr m1')
  have s₂ := S₂ a (mem_closedBall_zero_iff.mpr m2) a' (mem_closedBall_zero_iff.mpr m2')
  have n₁ := near u₁ P₁ ρ₁ b₁ ρ₁0 S₁ a m1 m3
  have n₁' := near u₁ P₁ ρ₁ b₁ ρ₁0 S₁ a' m1' m3'
  have n₂ := near e P₂ ρ₂ b₂ ρ₂0 S₂ a m2 m3
  have n₂' := near e P₂ ρ₂ b₂ ρ₂0 S₂ a' m2' m3'
  have cl : ∀ {v : Dir E}, ‖(v : E) - u₁‖ ≤ 2 / 1000 → ‖(v : E) - e‖ ≤ 1 / 100 := fun {v} h => by
    calc ‖(v : E) - e‖ = ‖((v : E) - u₁) + (u₁ - e)‖ := by congr 1; abel
      _ ≤ 2 / 1000 + 8 / 1000 := (norm_add_le _ _).trans (add_le_add h u₁e)
      _ = _ := by norm_num
  show ‖(flow F T ((flow F T (x, nrm u₁ (u₁ + P₁ a))).1, nrm e (e + P₂ a))).1 - (flow F T ((flow F T (x, nrm u₁ (u₁ + P₁ a'))).1, nrm e (e + P₂ a'))).1 -
    lam⁻¹ • A (a - a')‖ ≤ 7 / 10000 / lam * ‖a - a'‖
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = nrm u₁ (u₁ + P₁ a) := ⟨_, rfl⟩
  obtain ⟨v₁', hv₁'⟩ : ∃ v, v = nrm u₁ (u₁ + P₁ a') := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v, v = nrm e (e + P₂ a) := ⟨_, rfl⟩
  obtain ⟨v₂', hv₂'⟩ : ∃ v, v = nrm e (e + P₂ a') := ⟨_, rfl⟩
  rw [← hv₁] at n₁ s₁ ⊢
  rw [← hv₁'] at n₁' s₁ ⊢
  rw [← hv₂] at n₂ s₂ ⊢
  rw [← hv₂'] at n₂' s₂ ⊢
  -- the two trajectories
  have h1 := H lam l0 x e ne he (x, v₁') (x, v₁) (by simp [T0.le]) (by simp [T0.le]) (cl n₁') (cl n₁)
  have dis : ∀ v : Dir E, ‖(flow F T (x, v)).1 - x‖ ≤ T := fun v => (disp_flow lF T (x, v)).trans (abs_of_pos T0).le
  have h2 := H lam l0 x e ne he ((flow F T (x, v₁')).1, v₂') ((flow F T (x, v₁)).1, v₂) (dis _) (dis _) (n₂'.trans (by norm_num)) (n₂.trans (by norm_num))
  simp only [sub_self, sub_zero, norm_zero, mul_zero, add_zero] at h1
  dsimp only at h2
  obtain ⟨y, hy⟩ : ∃ y, y = (flow F T (x, v₁)).1 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y, y = (flow F T (x, v₁')).1 := ⟨_, rfl⟩
  rw [← hy, ← hy'] at h1 h2 ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = (flow F T (y, v₂)).1 := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z, z = (flow F T (y', v₂')).1 := ⟨_, rfl⟩
  rw [← hz, ← hz'] at h2 ⊢
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a - a'‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at s₁ s₂ ⊢
  have g₁ : ‖(v₁ : E) - v₁'‖ ≤ (1 + 1 / 100000) * δ := by
    calc _ = ‖((v₁ : E) - v₁' - P₁ (a - a')) + P₁ (a - a')‖ := by congr 1; abel
      _ ≤ 1 / 100000 * δ + δ := (norm_add_le _ _).trans (add_le_add s₁ ((b₁ _).trans hδ.ge))
      _ = _ := by ring
  have g₂ : ‖(v₂ : E) - v₂'‖ ≤ (1 + 1 / 100000) * δ := by
    calc _ = ‖((v₂ : E) - v₂' - P₂ (a - a')) + P₂ (a - a')‖ := by congr 1; abel
      _ ≤ 1 / 100000 * δ + δ := (norm_add_le _ _).trans (add_le_add s₂ ((b₂ _).trans hδ.ge))
      _ = _ := by ring
  have k₁ : ‖lam • (y - y') - bal (e : E) ((v₁ : E) - v₁')‖ ≤ 32 / 100000 * δ := by
    refine h1.trans ?_
    calc (3 * (1 / 100) ^ 2 + C / lam) * ‖(v₁ : E) - v₁'‖ ≤ (3 * (1 / 100) ^ 2 + 1 / 100000) * ((1 + 1 / 100000) * δ) := by gcongr
      _ ≤ _ := by linarith
  have k₂ : ‖y - y'‖ ≤ 2 * δ / lam := by
    rw [le_div_iff₀ lp]
    calc ‖y - y'‖ * lam = ‖(lam • (y - y') - bal (e : E) ((v₁ : E) - v₁')) + bal (e : E) ((v₁ : E) - v₁')‖ := by
          rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg lp.le, mul_comm]
      _ ≤ 32 / 100000 * δ + (1 + 1 / 100000) * δ := (norm_add_le _ _).trans (add_le_add k₁ ((norm_bal_le ne _).trans g₁))
      _ ≤ _ := by linarith
  have k₃ : ‖lam • (z - z' - (y - y')) - bal (e : E) ((v₂ : E) - v₂')‖ ≤ 34 / 100000 * δ := by
    refine h2.trans ?_
    calc (3 * (1 / 100) ^ 2 + C / lam) * ‖(v₂ : E) - v₂'‖ + C * ‖y - y'‖ ≤ (3 * (1 / 100) ^ 2 + 1 / 100000) * ((1 + 1 / 100000) * δ) + C * (2 * δ / lam) := by gcongr
      _ = (3 * (1 / 100) ^ 2 + 1 / 100000) * ((1 + 1 / 100000) * δ) + C / lam * (2 * δ) := by ring
      _ ≤ (3 * (1 / 100) ^ 2 + 1 / 100000) * ((1 + 1 / 100000) * δ) + 1 / 100000 * (2 * δ) := by gcongr
      _ ≤ _ := by linarith
  have id : z - z' - lam⁻¹ • A (a - a') = lam⁻¹ • ((lam • (z - z' - (y - y')) - bal (e : E) ((v₂ : E) - v₂')) + (lam • (y - y') - bal (e : E) ((v₁ : E) - v₁')) +
      (bal (e : E) ((v₁ : E) - v₁' - P₁ (a - a')) + bal (e : E) ((v₂ : E) - v₂' - P₂ (a - a')))) := by
    rw [← balA, bal_add, bal_sub _ _ (P₁ _), bal_sub _ _ (P₂ _)]
    simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ lp.ne', one_smul]
    abel
  rw [id, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr lp.le)]
  calc _ ≤ lam⁻¹ * (34 / 100000 * δ + 32 / 100000 * δ + (1 / 100000 * δ + 1 / 100000 * δ)) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k₃ k₁)) ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · exact (norm_bal_le ne _).trans s₁
        · exact (norm_bal_le ne _).trans s₂
    _ ≤ lam⁻¹ * (7 / 10000 * δ) := by gcongr; linarith
    _ = _ := by ring

end RTS.OntoPair
