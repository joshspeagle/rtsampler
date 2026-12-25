import RTS.Dynamics.Flow.BouguerInvariant

/-!
# Rays of a radial target stay in a plane (paper: `prop:radial-targets`, `prop:reduction`(i))
-/

open Real Set
open scoped RealInnerProductSpace

namespace RTS.PlaneRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `0 ≤ f`, `f 0 = 0` and `f' ≤ C f` on `[0, T]`, then `f T = 0`. -/
theorem zero_of_deriv_le {f f' : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T) (h0 : f 0 = 0) (hp : ∀ t, 0 ≤ f t)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 T, f' t ≤ C * f t) : f T = 0 := by
  have hg : ∀ t, HasDerivAt (fun t => f t * exp (-(C * t))) ((f' t - C * f t) * exp (-(C * t))) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => -(C * t)) (-C) t := by
        simpa using ((hasDerivAt_id' t).const_mul C).fun_neg
      exact ((hd t).mul h1.exp).congr_deriv (by ring)
  have ha : AntitoneOn (fun t => f t * exp (-(C * t))) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hg t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hb t ⟨ht.1.le, ht.2.le⟩]) (exp_pos _).le
  have := ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [h0, zero_mul] at this
  exact le_antisymm (nonpos_of_mul_nonpos_left this (exp_pos _)) (hp T)

variable {c : ℝ} {g g' : ℝ → ℝ} {x u : ℝ → E}

/-- The reversed ray solves the same equations. -/
theorem reverse (h : RadialRay c g g' x u) : RadialRay c g g' (fun t => x (-t)) (fun t => -u (-t)) where
  dg := h.dg
  dx t := by simpa [Function.comp_def] using (h.dx (-t)).scomp t (hasDerivAt_neg t)
  du t := by
    have := ((h.du (-t)).scomp t (hasDerivAt_neg t)).neg
    refine this.congr_deriv ?_
    simp only [inner_neg_right]
    module
  unit t := by rw [norm_neg]; exact h.unit _

/-- A direction orthogonal to the start stays orthogonal, forward in time. -/
theorem forward (h : RadialRay c g g' x u) (hg : Continuous g') {w : E} (h0 : ⟪x 0, w⟫ = 0)
    (h1 : ⟪u 0, w⟫ = 0) {T : ℝ} (hT : 0 ≤ T) : ⟪x T, w⟫ = 0 ∧ ⟪u T, w⟫ = 0 := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (h.dx t).continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (h.du t).continuousAt
  let k : ℝ → ℝ := fun t => 2 * c * g' (‖x t‖ ^ 2)
  have ck : Continuous k := by fun_prop
  have cq : Continuous fun t => |k t| + |k t * ⟪x t, u t⟫| := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn cq.continuousOn
  have da : ∀ t, HasDerivAt (fun t => ⟪x t, w⟫) ⟪u t, w⟫ t := fun t => by
    simpa using (h.dx t).inner ℝ (hasDerivAt_const t w)
  have db : ∀ t, HasDerivAt (fun t => ⟪u t, w⟫) (-(k t) * (⟪x t, w⟫ - ⟪x t, u t⟫ * ⟪u t, w⟫)) t :=
    fun t => by
      refine ((h.du t).inner ℝ (hasDerivAt_const t w)).congr_deriv ?_
      simp only [inner_zero_right, inner_smul_left, inner_sub_left, RCLike.conj_to_real, k]
      ring
  have hd : ∀ t, HasDerivAt (fun t => ⟪x t, w⟫ ^ 2 + ⟪u t, w⟫ ^ 2) (2 * ⟪x t, w⟫ * ⟪u t, w⟫ +
      2 * ⟪u t, w⟫ * (-(k t) * (⟪x t, w⟫ - ⟪x t, u t⟫ * ⟪u t, w⟫))) t := fun t => by
    refine (((da t).pow 2).add ((db t).pow 2)).congr_deriv ?_
    norm_num
  have hz := zero_of_deriv_le (C := 1 + 3 * M) hT (by simp [h0, h1]) (fun t => by positivity) hd
    fun t ht => by
      have hb := hM t ht
      rw [norm_eq_abs, abs_of_nonneg (by positivity)] at hb
      have b1 : |k t| ≤ M := by linarith [abs_nonneg (k t * ⟪x t, u t⟫)]
      have b2 : |k t * ⟪x t, u t⟫| ≤ M := by linarith [abs_nonneg (k t)]
      set a := ⟪x t, w⟫
      set b := ⟪u t, w⟫
      have M0 : 0 ≤ M := (abs_nonneg _).trans b1
      have e1 : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have e2 : -(k t) * (2 * a * b) ≤ M * (a ^ 2 + b ^ 2) := by
        have : |2 * a * b| ≤ a ^ 2 + b ^ 2 := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (a + b)], by nlinarith [sq_nonneg (a - b)]⟩
        calc -(k t) * (2 * a * b) ≤ |-(k t) * (2 * a * b)| := le_abs_self _
          _ = |k t| * |2 * a * b| := by rw [abs_mul, abs_neg]
          _ ≤ _ := mul_le_mul b1 this (abs_nonneg _) M0
      have e3 : 2 * (k t * ⟪x t, u t⟫) * b ^ 2 ≤ 2 * M * b ^ 2 := by
        have := (le_abs_self (k t * ⟪x t, u t⟫)).trans b2
        nlinarith [sq_nonneg b]
      have e4 : 0 ≤ M * a ^ 2 := by positivity
      have e5 : 2 * a * b + 2 * b * (-(k t) * (a - ⟪x t, u t⟫ * b)) =
          2 * a * b + -(k t) * (2 * a * b) + 2 * (k t * ⟪x t, u t⟫) * b ^ 2 := by ring
      rw [e5]
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg M0 (sq_nonneg b)]
  constructor <;> nlinarith [sq_nonneg ⟪x T, w⟫, sq_nonneg ⟪u T, w⟫]

/-- `prop:radial-targets`, `prop:reduction`(i): a ray stays in the plane spanned by its start. -/
theorem mem_span (h : RadialRay c g g' x u) (hg : Continuous g') (t : ℝ) :
    x t ∈ Submodule.span ℝ {x 0, u 0} ∧ u t ∈ Submodule.span ℝ {x 0, u 0} := by
  let V := Submodule.span ℝ {x 0, u 0}
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp)
  have key : ∀ w ∈ Vᗮ, ⟪x t, w⟫ = 0 ∧ ⟪u t, w⟫ = 0 := fun w hw => by
    have w0 : ⟪x 0, w⟫ = 0 := hw _ (Submodule.subset_span (by simp))
    have w1 : ⟪u 0, w⟫ = 0 := hw _ (Submodule.subset_span (by simp))
    rcases le_total 0 t with ht | ht
    · exact forward h hg w0 w1 ht
    · have := forward (reverse h) hg (w := w) (by simpa using w0) (by simpa using w1)
        (neg_nonneg.mpr ht)
      simpa using this
  have back : ∀ v : E, (∀ w ∈ Vᗮ, ⟪v, w⟫ = 0) → v ∈ V := fun v hv => by
    rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal']
    exact hv
  exact ⟨back _ fun w hw => (key w hw).1, back _ fun w hw => (key w hw).2⟩

end RTS.PlaneRay
