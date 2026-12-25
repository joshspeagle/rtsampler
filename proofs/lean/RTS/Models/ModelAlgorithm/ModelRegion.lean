import RTS.Models.ModelAlgorithm.ModelStepAlgebra
import RTS.Models.ModelAlgorithm.ModelRegionLevel
import RTS.Accuracy.GrowingNoise.GrowthKernels

/-!
# The region on which one step of the algorithm is small (paper: `thm:models`)

`Data` collects what the theorem needs of a model: the mean score `s = -∇L`, the error `n b` of the mean score of the batch `b`, the
estimate `S b` of its covariance, the damping `Kh h b`, and a function `M ≥ 0` with `M ≤ c (1 + L)`. The algorithm with a check goes
back to a fixed state when `M(x) + |v|² > l h`. `Check` is the condition on the level `l`: it grows faster than `log (1 / h)`, and
everything that occurs in one step is at most `h ^ (-1/16)` where `M(x) + |v|² ≤ l h + 3`. `check_self` finds such a level for `M = L`
and every model. `MdlRunRadius` has an explicit level for `M(x) = |x|²`.

`Good` lists the bounds at one step size, `good` derives them from `Check`, and `out` says that outside the region every power of `h`
is dominated by `exp (θ (L(x) + |v|²))`. `Good.pos` and `Good.taylor` control `M` and `L` along short moves that start in the region.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunRegion

open MdlDefs StepExpansion GaussIBP MdlRunVel MdlRunAlg MdlRunLevel
open GrowTerm (Alg)
open GrowKernel (Msr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section moves

variable {L : E → ℝ} {x w : E} {H : ℝ}

/-- `L` rises by at most one along a move `w` if its derivative is less than `1 / |w|` where `L ≤ L x + 1`. -/
theorem stay (cL : ContDiff ℝ ∞ L) (b : ∀ y, L y ≤ L x + 1 → ‖fderiv ℝ L y‖ ≤ H) (hw : H * ‖w‖ < 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, L (x + t • w) ≤ L x + 1 := by
  by_contra k
  push Not at k
  obtain ⟨t₁, ht₁, h₁⟩ := k
  let φ : ℝ → ℝ := fun t => L (x + t • w)
  have dφ : ∀ t, HasDerivAt φ (fderiv ℝ L (x + t • w) w) t := fun t => by
    have k : HasDerivAt (fun t : ℝ => x + t • w) w t := by simpa using ((hasDerivAt_id t).smul_const w).const_add x
    exact ((cL.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t k
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (dφ t).continuousAt
  have cK : IsCompact (Set.Icc (0 : ℝ) 1 ∩ {t | L x + 1 ≤ φ t}) := isCompact_Icc.inter_right (isClosed_le continuous_const cφ)
  obtain ⟨t, ⟨ht, htK⟩, mt⟩ := cK.exists_isLeast ⟨t₁, ht₁, h₁.le⟩
  have htK : L x + 1 ≤ φ t := htK
  have φ0 : φ 0 = L x := by simp [φ]
  have t0 : 0 < t := by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, φ0] at htK; linarith
    · exact e
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope φ (fun t => fderiv ℝ L (x + t • w) w) t0 cφ.continuousOn fun u _ => dφ u
  have c1 : L (x + c • w) ≤ L x + 1 := by
    by_contra q
    push Not at q
    exact absurd (mt ⟨⟨hc.1.le, hc.2.le.trans ht.2⟩, q.le⟩) (not_le.mpr hc.2)
  have o := (le_abs_self _).trans ((fderiv ℝ L (x + c • w)).le_opNorm w)
  have o2 := mul_le_mul_of_nonneg_right (b _ c1) (norm_nonneg w)
  rw [e, φ0, sub_zero, div_le_iff₀ t0] at o
  have : ‖fderiv ℝ L (x + c • w)‖ * ‖w‖ * t ≤ 1 * 1 := by
    have := mul_nonneg (norm_nonneg (fderiv ℝ L (x + c • w))) (norm_nonneg w)
    exact mul_le_mul (by linarith) ht.2 t0.le zero_le_one
  have q : ‖fderiv ℝ L (x + c • w)‖ * ‖w‖ < 1 := by linarith
  have : ‖fderiv ℝ L (x + c • w)‖ * ‖w‖ * t < 1 := by
    have := mul_nonneg (norm_nonneg (fderiv ℝ L (x + c • w))) (norm_nonneg w)
    nlinarith [ht.2]
  linarith

/-- The first-order expansions of the derivative and of the function along a move. -/
theorem expand (cL : ContDiff ℝ ∞ L) (b : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ L) (x + t • w)‖ ≤ H) :
    ‖fderiv ℝ L (x + w) - fderiv ℝ L x‖ ≤ H * ‖w‖ ∧ |L (x + w) - L x - fderiv ℝ L x w| ≤ H * ‖w‖ ^ 2 := by
  have cd : Differentiable ℝ (fderiv ℝ L) := (cL.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have dL : Differentiable ℝ L := cL.differentiable (by simp)
  have pt : ∀ y ∈ segment ℝ x (x + w), ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • w := fun y hy => by
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, ht, by simp⟩
  have cv := convex_segment (𝕜 := ℝ) x (x + w)
  have H0 : 0 ≤ H := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ L) (x + (0 : ℝ) • w))) (b 0 ⟨le_rfl, zero_le_one⟩)
  have one : ∀ y ∈ segment ℝ x (x + w), ‖fderiv ℝ L y - fderiv ℝ L x‖ ≤ H * ‖w‖ := fun y hy => by
    have := cv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ L) (C := H) (fun y _ => cd y) (fun y hy => by
      obtain ⟨t, ht, rfl⟩ := pt y hy; exact b t ht) (left_mem_segment ℝ _ _) hy
    refine this.trans (mul_le_mul_of_nonneg_left ?_ H0)
    obtain ⟨t, ht, rfl⟩ := pt y hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ⟨one _ (right_mem_segment ℝ _ _), ?_⟩
  have := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun y => L y - fderiv ℝ L x y)
    (f' := fun y => fderiv ℝ L y - fderiv ℝ L x) (C := H * ‖w‖)
    (fun y _ => ((dL y).hasFDerivAt.sub (fderiv ℝ L x).hasFDerivAt).hasFDerivWithinAt) one
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  calc _ = |L (x + w) - fderiv ℝ L x (x + w) - (L x - fderiv ℝ L x x)| := by rw [map_add]; congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

end moves

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β]

/-- **The data of one step for a model.** `s = -∇L` is the mean score, `n b` the error of the score of the batch `b`, `S b` the
estimate of its covariance. The damping `Kh h b` is `1 - h² S b / 2` up to `h⁴ A²` where `h² A` is at most `κ`, and `A` may grow
like a slow function. The function `M` of the check is nonnegative and at most a multiple of `1 + L`. -/
structure Data (L M : E → ℝ) (F s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (ν : Measure β)
    (Kh : ℝ → β → E → E →L[ℝ] E) (A : E → ℝ) (κ : ℝ) : Prop where
  model : Model L F
  sM : ContDiff ℝ ∞ M
  M0 : ∀ x, 0 ≤ M x
  leM : ∃ c : ℝ, ∀ x, M x ≤ c * (1 + L x)
  grad : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫
  alg : Alg (Nm L) {0} s n S ν
  msr : ∀ h, Msr s n (Kh h)
  κ0 : 0 < κ
  A0 : ∀ x, 0 ≤ A x
  sA : Slow (Nm L) fun z : E × E => A z.1
  damp : ∀ h, 0 < h → ∀ b x, h ^ 2 * A x ≤ κ → ‖Kh h b x - (1 - (h ^ 2 / 2) • S b x)‖ ≤ h ^ 4 * A x ^ 2

/-- The size of everything that occurs in one step at the position `x`. -/
noncomputable def size (L M : E → ℝ) (F s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (A : E → ℝ) (x : E) : ℝ :=
  ‖F x‖ + ‖fderiv ℝ L x‖ + ‖fderiv ℝ M x‖ + ‖fderiv ℝ (fderiv ℝ L) x‖ + ‖s x‖ + ∑ b, ‖n b x‖ + ∑ b, ‖S b x‖ + A x

/-- **The condition on the level of the check.** -/
structure Check (L M : E → ℝ) (F s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (A : E → ℝ) (l : ℝ → ℝ) : Prop where
  top : Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop
  small : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z : E × E, Nm M z ≤ l h + 3 → ‖z.2‖ + size L M F s n S A z.1 ≤ h ^ (-(1 / 16 : ℝ))

/-- At the step `h` everything that occurs in one step is at most `H` where `M(x) + |v|² ≤ l + 3`, and `h H ^ 8 ≤ ε`. -/
structure Good (L M : E → ℝ) (F s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (Kh : ℝ → β → E → E →L[ℝ] E) (A : E → ℝ)
    (h l H ε : ℝ) : Prop where
  h0 : 0 < h
  h1 : h ≤ 1
  H1 : 1 ≤ H
  small : h * H ^ 8 ≤ ε
  bv : ∀ z : E × E, Nm M z ≤ l + 3 → ‖z.2‖ ≤ H
  bF : ∀ x, M x ≤ l + 3 → ‖F x‖ ≤ H
  bs : ∀ x, M x ≤ l + 3 → ‖s x‖ ≤ H
  dL : ∀ x, M x ≤ l + 3 → ‖fderiv ℝ L x‖ ≤ H
  dM : ∀ x, M x ≤ l + 3 → ‖fderiv ℝ M x‖ ≤ H
  d2L : ∀ x, M x ≤ l + 3 → ‖fderiv ℝ (fderiv ℝ L) x‖ ≤ H
  bn : ∀ b x, M x ≤ l + 3 → ‖n b x‖ ≤ H
  bS : ∀ b x, M x ≤ l + 3 → ‖S b x‖ ≤ H
  bA : ∀ x, M x ≤ l + 3 → A x ≤ H
  bK : ∀ b x, M x ≤ l + 3 → ‖Kh h b x - (1 - (h ^ 2 / 2) • S b x)‖ ≤ h ^ 4 * A x ^ 2

variable {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E}
  {A : E → ℝ} {κ h l H ε : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slow_fst (one : ∀ x, 1 ≤ L x) {f : E → ℝ} (hf : ∀ θ : ℝ, 0 < θ → ∃ A : ℝ, ∀ x, |f x| ≤ A * exp (θ * L x)) :
    Slow (Nm L) fun z => f z.1 := fun θ hθ => by
  obtain ⟨A, hA⟩ := hf θ hθ
  refine ⟨|A|, abs_nonneg _, fun z => (hA z.1).trans ?_⟩
  have : L z.1 ≤ Nm L z := le_add_of_nonneg_right (sq_nonneg _)
  calc _ ≤ |A| * exp (θ * L z.1) := by gcongr; exact le_abs_self A
    _ ≤ _ := by gcongr

/-- **Every model has a level for the check with `M = L`.** -/
theorem check_self (D : Data L L F s n S ν Kh A κ) : ∃ l : ℝ → ℝ, Check L L F s n S A l := by
  have h := D.model
  have N0 := MdlCutLaw.Nm_nonneg h.one
  have Q := vel_Nm h.smooth.continuous h.one
  have s1 : Slow (Nm L) fun z : E × E => ‖z.2‖ := (SC_snd Q).slow
  have s2 : Slow (Nm L) fun z : E × E => ‖F z.1‖ := by
    obtain ⟨C, hC⟩ := h.size
    refine slow_sq N0 (abs_nonneg C) fun z => (hC z.1).trans ?_
    have a := h.one z.1
    have : L z.1 ≤ 1 + Nm L z := by unfold Nm; linarith [sq_nonneg ‖z.2‖]
    exact mul_le_mul (le_abs_self C) this (by linarith) (abs_nonneg C)
  have s3 : Slow (Nm L) fun z : E × E => ‖fderiv ℝ L z.1‖ := slow_fst (f := fun x => ‖fderiv ℝ L x‖) h.one fun θ hθ => by
    obtain ⟨A, hA⟩ := h.slow 1 θ hθ
    exact ⟨A, fun x => by rw [abs_of_nonneg (norm_nonneg _), ← norm_iteratedFDeriv_one]; exact hA x⟩
  have s4 : Slow (Nm L) fun z : E × E => ‖fderiv ℝ (fderiv ℝ L) z.1‖ :=
      slow_fst (f := fun x => ‖fderiv ℝ (fderiv ℝ L) x‖) h.one fun θ hθ => by
    obtain ⟨A, hA⟩ := h.slow 2 θ hθ
    exact ⟨A, fun x => by
      rw [abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ L) x)), ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hA x⟩
  have s5 : Slow (Nm L) fun z : E × E => ‖s z.1‖ := D.alg.scs.slow
  have s6 : Slow (Nm L) fun z : E × E => ∑ b, ‖n b z.1‖ := Slow.sum _ N0 fun b _ => (D.alg.scn b).slow
  have s7 : Slow (Nm L) fun z : E × E => ∑ b, ‖S b z.1‖ := Slow.sum _ N0 fun b _ => (D.alg.scS b).slow
  have sG : Slow (Nm L) fun z : E × E => ‖z.2‖ + size L L F s n S A z.1 :=
    s1.add ((((((((s2.add s3).add s3).add s4).add s5).add s6).add s7).add D.sA))
  obtain ⟨l, hl, hG⟩ := level sG
  refine ⟨l, hl, ?_⟩
  filter_upwards [hG (1 / 16) (by norm_num)] with h a z hz
  exact (le_abs_self _).trans (a z hz)

/-- **On the region every step is small**, for all small `h`. -/
theorem good (D : Data L M F s n S ν Kh A κ) {l : ℝ → ℝ} (T : Check L M F s n S A l) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Good L M F s n S Kh A h (l h) (h ^ (-(1 / 16 : ℝ))) ε := by
  have m0 : 0 < min ε κ := lt_min ε0 D.κ0
  have t : Tendsto (fun h : ℝ => h ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (0 ^ (1 / 2 : ℝ))) :=
      (continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    rw [zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [T.small, small_one, t.eventually_lt_const m0] with h a h01 c
  have h0 := h01.1
  obtain ⟨H, hH⟩ : ∃ H, H = h ^ (-(1 / 16 : ℝ)) := ⟨_, rfl⟩
  rw [← hH] at a ⊢
  have H1 : 1 ≤ H := by rw [hH]; exact one_le_rpow_of_pos_of_le_one_of_nonpos h0 h01.2.le (by norm_num)
  have e8 : h * H ^ 8 = h ^ (1 / 2 : ℝ) := by
    rw [hH, ← rpow_natCast, ← rpow_mul h0.le]
    nth_rewrite 1 [← rpow_one h]
    rw [← rpow_add h0]; norm_num
  have sm : h * H ^ 8 ≤ min ε κ := by rw [e8]; exact c.le
  have p : ∀ x : E, 0 ≤ ‖F x‖ ∧ 0 ≤ ‖fderiv ℝ L x‖ ∧ 0 ≤ ‖fderiv ℝ M x‖ ∧ 0 ≤ ‖fderiv ℝ (fderiv ℝ L) x‖ ∧ 0 ≤ ‖s x‖ ∧
      0 ≤ ∑ b, ‖n b x‖ ∧ 0 ≤ ∑ b, ‖S b x‖ ∧ 0 ≤ A x := fun x =>
    ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg (fderiv ℝ (fderiv ℝ L) x), norm_nonneg _,
      sum_nonneg fun _ _ => norm_nonneg _, sum_nonneg fun _ _ => norm_nonneg _, D.A0 _⟩
  have G2 : ∀ x, M x ≤ l h + 3 → size L M F s n S A x ≤ H := fun x hx => by
    simpa using a (x, 0) (by unfold Nm; simpa using hx)
  have AH : ∀ x, M x ≤ l h + 3 → A x ≤ H := fun x hx => by
    have := G2 x hx; have q := p x; unfold size at this; linarith
  refine ⟨h0, h01.2.le, H1, sm.trans (min_le_left _ _), fun z hz => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun b x hx => ?_, fun b x hx => ?_, AH, fun b x hx => D.damp h h0 b x ?_⟩
  · have := a z hz; have q := p z.1; unfold size at this; linarith
  · have := G2 x hx; have q := p x; unfold size at this; linarith
  · have := G2 x hx; have q := p x; unfold size at this; linarith
  · have := G2 x hx; have q := p x; unfold size at this; linarith
  · have := G2 x hx; have q := p x; unfold size at this; linarith
  · have := G2 x hx; have q := p x; unfold size at this; linarith
  · have := G2 x hx; have q := p x
    have o := single_le_sum (f := fun b => ‖n b x‖) (fun _ _ => norm_nonneg _) (mem_univ b)
    unfold size at this; beta_reduce at o; linarith
  · have := G2 x hx; have q := p x
    have o := single_le_sum (f := fun b => ‖S b x‖) (fun _ _ => norm_nonneg _) (mem_univ b)
    unfold size at this; beta_reduce at o; linarith
  · calc h ^ 2 * A x ≤ h ^ 2 * H := by gcongr; exact AH x hx
      _ = h * (h * H) := by ring
      _ ≤ 1 * (h * H ^ 8) := by gcongr; exacts [h01.2.le, le_self_pow₀ H1 (by norm_num)]
      _ ≤ κ := by rw [one_mul]; exact sm.trans (min_le_right _ _)

/-- The function of the check is at most a multiple of the weight. -/
theorem Data.le_Nm (D : Data L M F s n S ν Kh A κ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ z : E × E, Nm M z ≤ c * (1 + Nm L z) := by
  obtain ⟨c, hc⟩ := D.leM
  refine ⟨max c 1, le_max_right _ _, fun z => ?_⟩
  have a := D.model.one z.1
  have b : c * (1 + L z.1) ≤ max c 1 * (1 + L z.1) := by gcongr; exact le_max_left _ _
  have d : ‖z.2‖ ^ 2 ≤ max c 1 * ‖z.2‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
  have := hc z.1
  unfold Nm; linarith

/-- **Outside the region every power of `h` is dominated.** -/
theorem out (D : Data L M F s n S ν Kh A κ) {l : ℝ → ℝ} (hl : Tendsto (fun h => l h / log (1 / h)) (𝓝[>] 0) atTop) (p : ℕ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → ∀ z : E × E, l h < Nm M z → 1 ≤ C * h ^ p * exp (θ * Nm L z) := by
  obtain ⟨c, c1, hc⟩ := D.le_Nm
  have c0 : 0 < c := by linarith
  obtain ⟨C, C0, hC⟩ := far hl p (θ := θ / c) (by positivity)
  refine ⟨C * exp θ, by positivity, fun h h0 h1 z hz => ?_⟩
  calc (1 : ℝ) ≤ C * h ^ p * exp (θ / c * Nm M z) := hC h h0 h1 _ (add_nonneg (D.M0 _) (sq_nonneg _)) hz
    _ ≤ C * h ^ p * exp (θ + θ * Nm L z) := by
        gcongr
        calc θ / c * Nm M z ≤ θ / c * (c * (1 + Nm L z)) := by gcongr; exact hc z
          _ = _ := by field_simp
    _ = _ := by rw [exp_add]; ring

section use

variable (R : Good L M F s n S Kh A h l H ε)
include R

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] in
/-- Powers of `H` up to the eighth are made up for by one factor `h`. -/
theorem Good.pow {k : ℕ} (hk : k ≤ 8) : h * H ^ k ≤ ε :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ R.H1 hk) R.h0.le).trans R.small

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] in
/-- Short moves of the position raise `M` and `L` by at most one. -/
theorem Good.pos (cL : ContDiff ℝ ∞ L) (cM : ContDiff ℝ ∞ M) {x w : E} (hx : M x ≤ l + 2) (hw : H * ‖w‖ < 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, M (x + t • w) ≤ M x + 1 ∧ L (x + t • w) ≤ L x + 1 := by
  have a := stay cM (x := x) (w := w) (fun y hy => R.dM y (by linarith)) hw
  intro t ht
  refine ⟨a t ht, ?_⟩
  have := (convex_segment (𝕜 := ℝ) x (x + t • w)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := L) (C := H)
    (fun y _ => (cL.differentiable (by simp)).differentiableAt) (fun y hy => ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    have h1 := (le_abs_self _).trans this
    have : H * (t * ‖w‖) ≤ H * ‖w‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) (zero_le_one.trans R.H1)
    linarith
  · rw [segment_eq_image'] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    refine R.dL _ ?_
    have := a (u * t) ⟨mul_nonneg hu.1 ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
    change M (x + u • (x + t • w - x)) ≤ l + 3
    rw [add_sub_cancel_left, smul_smul]
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] in
/-- The expansion of `L` and of the score along short moves. -/
theorem Good.taylor (cL : ContDiff ℝ ∞ L) (cM : ContDiff ℝ ∞ M) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {x w : E}
    (hx : M x ≤ l + 2) (hw : H * ‖w‖ < 1) : ‖s (x + w) - s x‖ ≤ H * ‖w‖ ∧ |L (x + w) - L x + ⟪s x, w⟫| ≤ H * ‖w‖ ^ 2 := by
  obtain ⟨a, b⟩ := expand (H := H) cL (x := x) (w := w) fun t ht => R.d2L _ (by linarith [(R.pos cL cM hx hw t ht).1])
  refine ⟨?_, by rwa [gr, sub_neg_eq_add] at b⟩
  have e : ⟪s (x + w) - s x, s (x + w) - s x⟫ = -((fderiv ℝ L (x + w) - fderiv ℝ L x) (s (x + w) - s x)) := by
    rw [_root_.sub_apply, gr, gr, inner_sub_left]; ring
  rw [real_inner_self_eq_norm_sq] at e
  have c := (neg_le_abs _).trans ((fderiv ℝ L (x + w) - fderiv ℝ L x).le_opNorm (s (x + w) - s x))
  rw [← e] at c
  rcases (norm_nonneg (s (x + w) - s x)).eq_or_lt with q | q
  · rw [← q]; exact (norm_nonneg _).trans a
  · refine le_trans (le_of_mul_le_mul_right ?_ q) a
    linarith

end use

end RTS.MdlRunRegion
