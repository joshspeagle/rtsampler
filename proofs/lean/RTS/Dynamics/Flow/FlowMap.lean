import RTS.Dynamics.Step.RayTracer

/-!
# The flow of the ray tracer (paper: `prop:step`(i), `thm:invariance`(ii))

`x' = u`, `u' = P_u F(x) = F(x) - (u·F(x)) u` on the phase space `E × S`, for a locally Lipschitz
field `F`. In the paper `F = c̃ s` with the score `s`. The flow `flow F t z` exists for all times,
because the field is cut off outside a ball that a curve of unit speed cannot reach by the time `T`.
It is unique, it is a group of homeomorphisms, and the velocity flip reverses it.
-/

open MeasureTheory Real Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace RTS.FlowMap

open RTS.Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : E → E}

/-- `P_u w = w - (u·w) u`. -/
noncomputable def tang (w u : E) : E := w - ⟪u, w⟫ • u

/-- The vector field of the flow on `E × E`. -/
noncomputable def field (F : E → E) (z : E × E) : E × E := (z.2, tang (F z.1) z.2)

/-- The inclusion of the phase space in `E × E`. -/
def emb (z : Phase E) : E × E := (z.1, (z.2 : E))

/-- A solution of `x' = u`, `u' = P_u F(x)` for all times. -/
def IsRay (F : E → E) (γ : ℝ → Phase E) : Prop :=
  ∀ t, HasDerivAt (fun t => (γ t).1) ((γ t).2 : E) t ∧
    HasDerivAt (fun t => ((γ t).2 : E)) (tang (F (γ t).1) (γ t).2) t

omit [InnerProductSpace ℝ E] in
theorem isometry_emb : Isometry (emb : Phase E → E × E) := by
  refine Isometry.of_dist_eq fun z z' => ?_
  simp [emb, Prod.dist_eq, Subtype.dist_eq]

theorem inner_tang (w u : E) : ⟪u, tang w u⟫ = ⟪u, w⟫ * (1 - ‖u‖ ^ 2) := by
  simp only [tang, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring

theorem norm_tang_le (w : E) {u : E} (hu : ‖u‖ = 1) : ‖tang w u‖ ≤ ‖w‖ := by
  have h : ‖tang w u‖ ^ 2 = ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
    rw [tang, norm_sub_sq_real, norm_smul, inner_smul_right, hu, real_inner_comm u w, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  exact le_of_sq_le_sq (by rw [h]; nlinarith [sq_nonneg ⟪u, w⟫]) (norm_nonneg _)

theorem locallyLipschitz_field (hF : LocallyLipschitz F) : LocallyLipschitz (field F) := by
  have h1 : ContDiff ℝ 1 (fun p : E × E => ((p.2, tang p.1 p.2) : E × E)) := by
    unfold tang
    exact contDiff_snd.prodMk (contDiff_fst.sub ((contDiff_snd.inner ℝ contDiff_fst).smul contDiff_snd))
  have h2 : LocallyLipschitz fun z : E × E => ((F z.1, z.2) : E × E) :=
    (hF.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk
      LipschitzWith.prod_snd.locallyLipschitz
  exact h1.locallyLipschitz.comp h2

theorem fst_deriv {γ : ℝ → E × E} {v : E × E} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).1) v.1 t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h

theorem snd_deriv {γ : ℝ → E × E} {v : E × E} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun t => (γ t).2) v.2 t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h

/-- A solution of a scalar linear equation with a bounded coefficient that starts at `0` is `0`. -/
theorem zero_of_linear {w b : ℝ → ℝ} {T C : ℝ} (hT : 0 < T) (hb : ∀ t ∈ Ioo (-T) T, |b t| ≤ C)
    (hw : ∀ t ∈ Ioo (-T) T, HasDerivAt w (b t * w t) t) (h0 : w 0 = 0) :
    ∀ t ∈ Ioo (-T) T, w t = 0 := by
  have h00 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hb 0 h00)
  have := ODE_solution_unique_of_mem_Ioo (v := fun t y => b t * y) (s := fun _ => univ)
    (K := ⟨C, C0⟩) (f := w) (g := fun _ => 0)
    (fun t ht => LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)) h00
    (fun t ht => ⟨hw t ht, mem_univ _⟩)
    (fun t _ => ⟨by simpa using hasDerivAt_const t (0 : ℝ), mem_univ _⟩) h0
  exact fun t ht => this ht

/-- A curve of speed at most `1` on `(-T, T)` stays within `|t|` of its start. -/
theorem disp_on {x v : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hx : ∀ t ∈ Ioo (-T) T, HasDerivAt x (v t) t) (hv : ∀ t ∈ Ioo (-T) T, ‖v t‖ ≤ 1) :
    ∀ t ∈ Ioo (-T) T, ‖x t - x 0‖ ≤ |t| := by
  intro t ht
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ioo (-T) T) (C := 1)
    (fun r hr => (hx r hr).hasDerivWithinAt) hv (convex_Ioo _ _)
    (⟨by linarith, hT⟩ : (0 : ℝ) ∈ Ioo (-T) T) ht
  simpa using this

variable [FiniteDimensional ℝ E]

/-- Existence on `(-T, T)`: the field is multiplied by a bump function that is `1` on the ball which
a curve of unit speed cannot leave by the time `T`. -/
theorem exists_on (hF : LocallyLipschitz F) (z : Phase E) {T : ℝ} (hT : 0 < T) :
    ∃ γ : ℝ → E × E, γ 0 = emb z ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt γ (field F (γ t)) t ∧ ‖(γ t).2‖ = 1 := by
  obtain ⟨χ, h1⟩ : ∃ χ : ContDiffBump ((z.1, 0) : E × E), χ.rIn = T + 1 :=
    ⟨⟨T + 1, T + 2, by positivity, by linarith⟩, rfl⟩
  have cχ : ContDiff ℝ 1 χ := χ.contDiff
  have hG : LocallyLipschitz fun y => χ y • field F y := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × (E × E) => p.1 • p.2) := contDiff_smul
    exact h1.locallyLipschitz.comp (cχ.locallyLipschitz.prodMk (locallyLipschitz_field hF))
  have sG : HasCompactSupport fun y => χ y • field F y := χ.hasCompactSupport.smul_right
  obtain ⟨M, hM⟩ := hG.continuous.bounded_above_of_compact_support sG
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨K, hK⟩ := (hG.locallyLipschitzOn (s := closedBall (emb z)
    (M * T))).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have pl : IsPicardLindelof (fun _ => fun y => χ y • field F y) (tmin := -T) (tmax := T)
      ⟨0, by constructor <;> linarith⟩ (emb z) ⟨M * T, by positivity⟩ 0 ⟨M, M0⟩ K := by
    refine IsPicardLindelof.of_time_independent (fun x _ => hM x) hK ?_
    simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
    exact le_rfl
  obtain ⟨γ, g0, hγ⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have g0 : γ 0 = emb z := g0
  have hγ' : ∀ t ∈ Ioo (-T) T, HasDerivAt γ (χ (γ t) • field F (γ t)) t := fun t ht =>
    (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- the velocity stays on the unit sphere
  have cb : Continuous fun y : E × E => χ y * ⟪y.2, F y.1⟫ :=
    cχ.continuous.mul (continuous_snd.inner (hF.continuous.comp continuous_fst))
  have sb : HasCompactSupport fun y : E × E => χ y * ⟪y.2, F y.1⟫ :=
    χ.hasCompactSupport.mul_right
  obtain ⟨M₂, hM₂⟩ := cb.bounded_above_of_compact_support sb
  have hu : ∀ t ∈ Ioo (-T) T, ‖(γ t).2‖ = 1 := by
    have h := zero_of_linear (w := fun t => ‖(γ t).2‖ ^ 2 - 1)
      (b := fun t => -2 * (χ (γ t) * ⟪(γ t).2, F (γ t).1⟫)) (C := 2 * M₂) hT
      (fun t _ => by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hM₂ (γ t)) (by norm_num : (0:ℝ) ≤ 2))
      (fun t ht => by
        refine (((snd_deriv (hγ' t ht)).norm_sq).sub_const 1).congr_deriv ?_
        simp only [Prod.smul_snd, field, inner_smul_right, inner_tang]; ring)
      (by simp [g0, emb])
    intro t ht
    have e : ‖(γ t).2‖ ^ 2 = 1 := by linarith [h t ht]
    nlinarith [norm_nonneg (γ t).2]
  -- the position moves at speed at most one, so the cut-off is not active
  have hx := disp_on hT (fun t ht => fst_deriv (hγ' t ht)) fun t ht => by
    simp only [Prod.smul_fst, field, norm_smul, hu t ht, mul_one, Real.norm_eq_abs,
      abs_of_nonneg χ.nonneg]
    exact χ.le_one
  refine ⟨γ, g0, fun t ht => ⟨?_, hu t ht⟩⟩
  have hin : γ t ∈ closedBall ((z.1, 0) : E × E) χ.rIn := by
    rw [mem_closedBall, dist_eq_norm, h1, Prod.norm_def]
    have h2 : ‖(γ t).1 - z.1‖ ≤ |t| := by simpa [g0, emb] using hx t ht
    have h3 : |t| < T := abs_lt.mpr ht
    refine max_le (h2.trans (by linarith)) ?_
    simp only [Prod.snd_sub, sub_zero, hu t ht]; linarith
  simpa [χ.one_of_mem_closedBall hin] using hγ' t ht

omit [FiniteDimensional ℝ E] in
/-- Both velocity and displacement bounds put a solution in a fixed compact set. -/
theorem mem_box {γ : ℝ → E × E} {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Ioo (-T) T, HasDerivAt γ (field F (γ t)) t ∧ ‖(γ t).2‖ = 1) :
    ∀ t ∈ Ioo (-T) T, γ t ∈ closedBall (γ 0).1 T ×ˢ closedBall (0 : E) 1 := by
  intro t ht
  have h1 := disp_on hT (fun t ht => fst_deriv (h t ht).1) (fun t ht => (h t ht).2.le) t ht
  have h3 : |t| < T := abs_lt.mpr ht
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact h1.trans h3.le, by simp [(h t ht).2]⟩

theorem lipschitzOn_box (hF : LocallyLipschitz F) (x : E) (T : ℝ) :
    ∃ K, LipschitzOnWith K (field F) (closedBall x T ×ˢ closedBall (0 : E) 1) :=
  ((locallyLipschitz_field hF).locallyLipschitzOn).exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

/-- Uniqueness on `(-T, T)`. -/
theorem unique_on (hF : LocallyLipschitz F) {γ₁ γ₂ : ℝ → E × E} {T : ℝ} (hT : 0 < T)
    (h1 : ∀ t ∈ Ioo (-T) T, HasDerivAt γ₁ (field F (γ₁ t)) t ∧ ‖(γ₁ t).2‖ = 1)
    (h2 : ∀ t ∈ Ioo (-T) T, HasDerivAt γ₂ (field F (γ₂ t)) t ∧ ‖(γ₂ t).2‖ = 1)
    (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Ioo (-T) T) := by
  obtain ⟨K, hK⟩ := lipschitzOn_box hF (γ₁ 0).1 T
  have m1 := mem_box hT h1
  have m2 := mem_box hT h2
  rw [← h0] at m2
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => field F)
    (s := fun _ => closedBall (γ₁ 0).1 T ×ˢ closedBall (0 : E) 1) (fun _ _ => hK)
    (⟨by linarith, hT⟩ : (0 : ℝ) ∈ Ioo (-T) T) (fun t ht => ⟨(h1 t ht).1, m1 t ht⟩)
    (fun t ht => ⟨(h2 t ht).1, m2 t ht⟩) h0

omit [FiniteDimensional ℝ E] in
theorem IsRay.emb {γ : ℝ → Phase E} (h : IsRay F γ) (t : ℝ) :
    HasDerivAt (fun t => emb (γ t)) (field F (emb (γ t))) t :=
  (h t).1.prodMk (h t).2

/-- `thm:invariance`(ii): the flow exists for all times. -/
theorem exists_isRay (hF : LocallyLipschitz F) (z : Phase E) :
    ∃ γ : ℝ → Phase E, γ 0 = z ∧ IsRay F γ := by
  have T0 : ∀ t : ℝ, 0 < |t| + 1 := fun t => by positivity
  choose sol h0 h1 using fun t : ℝ => exists_on hF z (T0 t)
  have key : ∀ T s : ℝ, |s| < |T| + 1 → sol s s = sol T s := by
    intro T s hs
    have hm : 0 < min (|s| + 1) (|T| + 1) := lt_min (T0 s) (T0 T)
    have s1 : Ioo (-min (|s| + 1) (|T| + 1)) (min (|s| + 1) (|T| + 1)) ⊆ Ioo (-(|s| + 1)) (|s| + 1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have s2 : Ioo (-min (|s| + 1) (|T| + 1)) (min (|s| + 1) (|T| + 1)) ⊆ Ioo (-(|T| + 1)) (|T| + 1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    refine unique_on hF hm (fun t ht => h1 s t (s1 ht)) (fun t ht => h1 T t (s2 ht))
      ((h0 s).trans (h0 T).symm) (abs_lt.mp (lt_min (by linarith) hs))
  have hn : ∀ t, ‖(sol t t).2‖ = 1 := fun t => (h1 t t (abs_lt.mp (by linarith))).2
  have hd : ∀ t, HasDerivAt (fun t => sol t t) (field F (sol t t)) t := by
    intro t
    refine (h1 t t (abs_lt.mp (by linarith))).1.congr_of_eventuallyEq ?_
    have : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 := continuous_abs.continuousAt.eventually_lt
      continuousAt_const (by simp)
    exact this.mono fun s hs => key t s hs
  refine ⟨fun t => ((sol t t).1, ⟨(sol t t).2, by simpa using hn t⟩), ?_, fun t => ?_⟩
  · have := h0 0
    ext1
    · simp [this, FlowMap.emb]
    · ext1; simp [this, FlowMap.emb]
  · exact ⟨fst_deriv (hd t), snd_deriv (hd t)⟩

open Classical in
/-- The flow `φ_t` of `x' = u`, `u' = P_u F(x)`. -/
noncomputable def flow (F : E → E) (t : ℝ) (z : Phase E) : Phase E :=
  if h : ∃ γ : ℝ → Phase E, γ 0 = z ∧ IsRay F γ then h.choose t else z

theorem flow_spec (hF : LocallyLipschitz F) (z : Phase E) :
    flow F 0 z = z ∧ IsRay F fun t => flow F t z := by
  have h := exists_isRay hF z
  have e : (fun t => flow F t z) = h.choose := by funext t; simp only [flow, dif_pos h]
  have e0 : flow F 0 z = h.choose 0 := congrFun e 0
  exact ⟨e0.trans h.choose_spec.1, e ▸ h.choose_spec.2⟩

theorem flow_zero (hF : LocallyLipschitz F) (z : Phase E) : flow F 0 z = z := (flow_spec hF z).1

theorem isRay_flow (hF : LocallyLipschitz F) (z : Phase E) : IsRay F fun t => flow F t z :=
  (flow_spec hF z).2

/-- Two solutions with the same start agree. -/
theorem IsRay.unique (hF : LocallyLipschitz F) {γ₁ γ₂ : ℝ → Phase E} (h1 : IsRay F γ₁)
    (h2 : IsRay F γ₂) (h0 : γ₁ 0 = γ₂ 0) (t : ℝ) : γ₁ t = γ₂ t := by
  have hT : 0 < |t| + 1 := by positivity
  have := unique_on hF hT (γ₁ := fun t => FlowMap.emb (γ₁ t)) (γ₂ := fun t => FlowMap.emb (γ₂ t))
    (fun t _ => ⟨h1.emb t, norm_dir _⟩) (fun t _ => ⟨h2.emb t, norm_dir _⟩) (by simp [h0])
    (abs_lt.mp (by linarith : |t| < |t| + 1))
  exact isometry_emb.injective this

theorem IsRay.eq_flow (hF : LocallyLipschitz F) {γ : ℝ → Phase E} (h : IsRay F γ) (t : ℝ) :
    γ t = flow F t (γ 0) :=
  h.unique hF (isRay_flow hF _) (flow_zero hF _).symm t

omit [FiniteDimensional ℝ E] in
theorem IsRay.shift {γ : ℝ → Phase E} (h : IsRay F γ) (a : ℝ) : IsRay F fun t => γ (a + t) :=
  fun t => ⟨(h (a + t)).1.comp_const_add a t, (h (a + t)).2.comp_const_add a t⟩

omit [FiniteDimensional ℝ E] in
theorem tang_neg (w u : E) : tang w (-u) = tang w u := by simp [tang]

omit [FiniteDimensional ℝ E] in
/-- Flipping and running time backwards from `S` maps solutions to solutions. -/
theorem IsRay.reverse {γ : ℝ → Phase E} (h : IsRay F γ) (S : ℝ) :
    IsRay F fun t => Sampler.flip (γ (S - t)) := by
  intro t
  have hS : HasDerivAt (fun t : ℝ => S - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub S
  constructor
  · simpa [Sampler.flip, Function.comp_def] using (h (S - t)).1.scomp t hS
  · have := ((h (S - t)).2.scomp t hS).neg
    simpa [Sampler.flip, tang_neg, Function.comp_def, Pi.neg_def] using this

/-- The group law. -/
theorem flow_add (hF : LocallyLipschitz F) (s t : ℝ) (z : Phase E) :
    flow F (s + t) z = flow F t (flow F s z) := by
  simpa using ((isRay_flow hF z).shift s).eq_flow hF t

theorem flow_neg_flow (hF : LocallyLipschitz F) (t : ℝ) (z : Phase E) :
    flow F (-t) (flow F t z) = z := by
  rw [← flow_add hF, add_neg_cancel, flow_zero hF]

theorem flow_flow_neg (hF : LocallyLipschitz F) (t : ℝ) (z : Phase E) :
    flow F t (flow F (-t) z) = z := by
  rw [← flow_add hF, neg_add_cancel, flow_zero hF]

/-- Reversal: `φ_S R φ_S = R`. -/
theorem flow_flip_flow (hF : LocallyLipschitz F) (S : ℝ) (z : Phase E) :
    flow F S (Sampler.flip (flow F S z)) = Sampler.flip z := by
  have := ((isRay_flow hF z).reverse S).eq_flow hF S
  simpa [flow_zero hF] using this.symm

theorem flow_neg (hF : LocallyLipschitz F) (t : ℝ) (z : Phase E) :
    flow F (-t) z = Sampler.flip (flow F t (Sampler.flip z)) := by
  have h := flow_flip_flow hF t (flow F (-t) z)
  rw [flow_flow_neg hF] at h
  rw [h, Sampler.flip_flip]

/-- `thm:invariance`(ii): `|x(t) - x(0)| ≤ |t|`. -/
theorem disp_flow (hF : LocallyLipschitz F) (t : ℝ) (z : Phase E) :
    ‖(flow F t z).1 - z.1‖ ≤ |t| := by
  have := disp_on (by positivity : 0 < |t| + 1) (fun r _ => (isRay_flow hF z r).1)
    (fun r _ => (norm_dir _).le) t (abs_lt.mp (by linarith))
  simpa [flow_zero hF] using this

theorem norm_flow_le (hF : LocallyLipschitz F) (t : ℝ) (z : Phase E) :
    ‖(flow F t z).1‖ ≤ ‖z.1‖ + |t| := by
  have := norm_sub_norm_le (flow F t z).1 z.1
  linarith [disp_flow hF t z]

omit [FiniteDimensional ℝ E] in
theorem IsRay.continuous {γ : ℝ → Phase E} (h : IsRay F γ) : Continuous γ := by
  rw [isometry_emb.isEmbedding.continuous_iff]
  exact continuous_iff_continuousAt.mpr fun t => (h.emb t).continuousAt

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem dist_flip (z z' : Phase E) : dist (Sampler.flip z) (Sampler.flip z') = dist z z' := by
  simp [Sampler.flip, Prod.dist_eq, Subtype.dist_eq]

/-- The flow is Lipschitz in the start, uniformly for `|x| ≤ R` and `|t| ≤ T`. -/
theorem lipschitz_flow (hF : LocallyLipschitz F) (R T : ℝ) :
    ∃ K : ℝ≥0, ∀ t, |t| ≤ T → ∀ z z' : Phase E, ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R →
      dist (flow F t z) (flow F t z') ≤ exp (K * |t|) * dist z z' := by
  obtain ⟨K, hK⟩ := lipschitzOn_box hF 0 (R + T)
  have main : ∀ t, 0 ≤ t → t ≤ T → ∀ z z' : Phase E, ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R →
      dist (flow F t z) (flow F t z') ≤ exp (K * t) * dist z z' := by
    intro t t0 tT z z' hz hz'
    have box : ∀ z : Phase E, ‖z.1‖ ≤ R → ∀ r ∈ Ico 0 t,
        emb (flow F r z) ∈ closedBall (0 : E) (R + T) ×ˢ closedBall (0 : E) 1 := by
      intro z hz r hr
      have := norm_flow_le hF r z
      rw [abs_of_nonneg hr.1] at this
      exact ⟨by rw [mem_closedBall_zero_iff]; change ‖(flow F r z).1‖ ≤ _; linarith [hr.2],
        by rw [mem_closedBall_zero_iff]; exact (norm_dir _).le⟩
    have c : ∀ z : Phase E, Continuous fun r => emb (flow F r z) := fun z =>
      isometry_emb.continuous.comp (isRay_flow hF z).continuous
    have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => field F) (K := K)
      (s := fun _ => closedBall (0 : E) (R + T) ×ˢ closedBall (0 : E) 1) (a := 0) (b := t)
      (δ := dist z z') (fun _ _ => hK) (c z).continuousOn
      (fun r _ => ((isRay_flow hF z).emb r).hasDerivWithinAt) (box z hz) (c z').continuousOn
      (fun r _ => ((isRay_flow hF z').emb r).hasDerivWithinAt) (box z' hz')
      (by rw [flow_zero hF, flow_zero hF, isometry_emb.dist_eq]) t ⟨t0, le_rfl⟩
    rwa [isometry_emb.dist_eq, sub_zero, mul_comm] at this
  refine ⟨K, fun t ht z z' hz hz' => ?_⟩
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact main t h ht z z' hz hz'
  · rw [abs_of_nonpos h] at ht ⊢
    have := main (-t) (by linarith) ht (Sampler.flip z) (Sampler.flip z') hz hz'
    have e : ∀ z, flow F t z = Sampler.flip (flow F (-t) (Sampler.flip z)) := fun z => by
      rw [← flow_neg hF, neg_neg]
    rwa [e, e, dist_flip, ← dist_flip z z']

/-- The flow is jointly continuous in time and start. -/
theorem continuous_flow (hF : LocallyLipschitz F) :
    Continuous fun p : ℝ × Phase E => flow F p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  obtain ⟨K, hK⟩ := lipschitz_flow hF (‖z₀.1‖ + 1) (|t₀| + 1)
  have ct := (isRay_flow hF z₀).continuous
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have lim : Tendsto (fun p : ℝ × Phase E => exp (K * (|t₀| + 1)) * dist p.2 z₀ +
      dist (flow F p.1 z₀) (flow F t₀ z₀)) (𝓝 (t₀, z₀)) (𝓝 0) := by
    have c : Continuous fun p : ℝ × Phase E => exp (K * (|t₀| + 1)) * dist p.2 z₀ +
        dist (flow F p.1 z₀) (flow F t₀ z₀) :=
      (continuous_const.mul (continuous_snd.dist continuous_const)).add
        ((ct.comp continuous_fst).dist continuous_const)
    simpa using c.tendsto (t₀, z₀)
  have e1 : ∀ᶠ p : ℝ × Phase E in 𝓝 (t₀, z₀), |p.1| < |t₀| + 1 :=
    (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (by simp)
  have e2 : ∀ᶠ p : ℝ × Phase E in 𝓝 (t₀, z₀), ‖p.2.1‖ < ‖z₀.1‖ + 1 :=
    (continuous_norm.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_lt
      continuousAt_const (by simp)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [e1, e2] with p h1 h2
  refine (dist_triangle _ (flow F p.1 z₀) _).trans (add_le_add ?_ le_rfl)
  refine (hK p.1 h1.le p.2 z₀ h2.le (by linarith)).trans ?_
  gcongr

theorem continuous_flow_right (hF : LocallyLipschitz F) (t : ℝ) : Continuous (flow F t) :=
  (continuous_flow hF).comp (continuous_const.prodMk continuous_id)

/-- `φ_t` is a homeomorphism of the phase space with inverse `φ_{-t}`. -/
noncomputable def flowHomeo (hF : LocallyLipschitz F) (t : ℝ) : Phase E ≃ₜ Phase E where
  toFun := flow F t
  invFun := flow F (-t)
  left_inv := flow_neg_flow hF t
  right_inv := flow_flow_neg hF t
  continuous_toFun := continuous_flow_right hF t
  continuous_invFun := continuous_flow_right hF (-t)

theorem flowHomeo_apply (hF : LocallyLipschitz F) (t : ℝ) (z : Phase E) :
    flowHomeo hF t z = flow F t z := rfl

section measurable

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_flow (hF : LocallyLipschitz F) :
    Measurable fun p : ℝ × Phase E => flow F p.1 p.2 := (continuous_flow hF).measurable

theorem measurable_flow_right (hF : LocallyLipschitz F) (t : ℝ) : Measurable (flow F t) :=
  (continuous_flow_right hF t).measurable

end measurable

omit [FiniteDimensional ℝ E] in
/-- A function of the position changes along the flow at the rate `∇V(x)·u`. -/
theorem IsRay.comp_deriv {γ : ℝ → Phase E} (h : IsRay F γ) {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    (hV : ∀ x, HasFDerivAt V (V' x) x) (t : ℝ) :
    HasDerivAt (fun t => V (γ t).1) (V' (γ t).1 ((γ t).2 : E)) t :=
  (hV _).comp_hasDerivAt t (h t).1

end RTS.FlowMap
