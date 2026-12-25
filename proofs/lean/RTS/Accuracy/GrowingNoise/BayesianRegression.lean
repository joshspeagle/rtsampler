import RTS.Accuracy.GrowingNoise.ClippedGlmBias

/-!
# Bayesian linear regression (paper: `thm:minibatch`)

`N` data points `t i = ⟪a i, x⟫ + noise` with variance `σ²`, and the prior `N(m₀, P⁻¹)`. The two halves of the batch have `B`
independent uniform draws each. The score computed from the data point `i` is `-P (x - m₀) + (N / σ²) (t i - ⟪a i, x⟫) a i`,
so the covariance of the score noise grows quadratically with `x`. Every condition of the bias theorems is verified:

* `regression_clip`: every `B ≥ 2`, with the data part of every score clipped at the length `R h ^ (-3/4)`, for any `R > 0`;
* `regression_large`: no clip, for `B` above a threshold that depends on the data, the prior and the cut.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.GrowRegression

open CutSharp GrowClip GrowData GrowMain GrowGlm GrowForce GrowGlmBias StepExpansion StepSplitting ChainBounds GrowExpand
open BatchVar (pr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Test functions -/

section test

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem test_of {f : E → ℝ} (h : SC (Nz : E × E → ℝ) fun z => f z.1) : Test (Nz : E × E → ℝ) {0} fun z => f z.1 :=
  ⟨h, fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩

theorem sc_fst : SC (Nz : E × E → ℝ) fun z => z.1 := by
  have h := force_affine (ContinuousLinearMap.id ℝ E) 0
  simpa using force_sc h.smooth h.bound

/-- Linear functions are in the class of the theorems, so they cover the posterior mean. -/
theorem test_lin (e : E) : Test (Nz : E × E → ℝ) {0} (fun z => ⟪e, z.1⟫) ∧ ∃ (k : ℕ) (C : ℝ), ∀ x : E, |⟪e, x⟫| ≤ C *
    (1 + ‖x‖ ^ 2) ^ k := by
  refine ⟨test_of (SC.clm quadN.nonneg (innerSL ℝ e) sc_fst), 1, ‖e‖, fun x => (abs_real_inner_le_norm _ _).trans ?_⟩
  rw [pow_one]; gcongr
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Products of two linear functions are in the class of the theorems, so they cover the posterior covariance. -/
theorem test_quad (e e' : E) : Test (Nz : E × E → ℝ) {0} (fun z => ⟪e, z.1⟫ * ⟪e', z.1⟫) ∧
    ∃ (k : ℕ) (C : ℝ), ∀ x : E, |⟪e, x⟫ * ⟪e', x⟫| ≤ C * (1 + ‖x‖ ^ 2) ^ k := by
  have V0 : ∀ z : E × E, 0 ≤ Nz z := quadN.nonneg
  have l := fun e : E => SC.clm V0 (innerSL ℝ e) sc_fst
  have p : SC (Nz : E × E → ℝ) fun z => ContinuousLinearMap.mul ℝ ℝ (innerSL ℝ e z.1) (innerSL ℝ e' z.1) :=
    SC.app (SC.clm V0 (ContinuousLinearMap.mul ℝ ℝ) (l e)) (l e')
  refine ⟨test_of (f := fun x => ⟪e, x⟫ * ⟪e', x⟫) p, 1, ‖e‖ * ‖e'‖, fun x => ?_⟩
  rw [abs_mul, pow_one]
  calc _ ≤ ‖e‖ * ‖x‖ * (‖e'‖ * ‖x‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
    _ = ‖e‖ * ‖e'‖ * ‖x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

end test

/-! ### The model -/

variable {N : ℕ}

/-- The negative logarithm of the posterior density, up to a constant. -/
noncomputable def nlp (P : E →L[ℝ] E) (m₀ : E) (a : Fin N → E) (t : Fin N → ℝ) (σ : ℝ) (x : E) : ℝ :=
  1 / 2 * ⟪x - m₀, P (x - m₀)⟫ + ∑ i, (t i - ⟪a i, x⟫) ^ 2 / (2 * σ ^ 2)

/-- The score of the posterior. -/
noncomputable def score (P : E →L[ℝ] E) (m₀ : E) (a : Fin N → E) (t : Fin N → ℝ) (σ : ℝ) (x : E) : E :=
  -P (x - m₀) + ∑ i, ((t i - ⟪a i, x⟫) / σ ^ 2) • a i

/-- The score computed from the data point `i`. -/
noncomputable def one (P : E →L[ℝ] E) (m₀ : E) (a : Fin N → E) (t : Fin N → ℝ) (σ : ℝ) (i : Fin N) (x : E) : E :=
  -P (x - m₀) + (N * (t i - ⟪a i, x⟫) / σ ^ 2) • a i

/-- The score computed from the data point `i`, with the data part shortened to the length `ℓ` where it is longer. -/
noncomputable def clp (P : E →L[ℝ] E) (m₀ : E) (a : Fin N → E) (t : Fin N → ℝ) (σ ℓ : ℝ) (i : Fin N) (x : E) : E :=
  -P (x - m₀) + clv ℓ ((N * (t i - ⟪a i, x⟫) / σ ^ 2) • a i)

/-- The score noise of the data point `i`. -/
noncomputable def noise (P : E →L[ℝ] E) (m₀ : E) (a : Fin N → E) (t : Fin N → ℝ) (σ : ℝ) (i : Fin N) (x : E) : E :=
  one P m₀ a t σ i x - score P m₀ a t σ x

/-- The two halves of the batch: `B` independent uniform draws each, with replacement. -/
noncomputable def draws (B N : ℕ) : Measure ((Fin B → Fin N) × (Fin B → Fin N)) := uniformOn Set.univ

instance [NeZero N] (B : ℕ) : IsProbabilityMeasure (draws B N) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem draws_eq [NeZero N] (B : ℕ) (b : (Fin B → Fin N) × (Fin B → Fin N)) : (draws B N).real {b} =
    pp (pr fun _ => 1 / (N : ℝ)) b := by
  rw [draws, Measure.real, uniformOn_univ, Measure.count_singleton]
  simp [pp, BatchVar.pr, ENNReal.toReal_div]

theorem clv_neg (ℓ : ℝ) (u : E) : clv ℓ (-u) = -clv ℓ u := by rw [clv, clv, norm_neg, smul_neg]

section model

variable {P : E →L[ℝ] E} {m₀ : E} {a : Fin N → E} {t : Fin N → ℝ} {σ : ℝ}

theorem deriv_sq (τ : ℝ) (σ : ℝ) : deriv (fun r => (τ - r) ^ 2 / (2 * σ ^ 2)) = fun r => (r - τ) / σ ^ 2 := by
  funext r
  have h : HasDerivAt (fun r => (τ - r) ^ 2 / (2 * σ ^ 2)) (2 * (τ - r) * (-1) / (2 * σ ^ 2)) r := by
    have h1 : HasDerivAt (fun r => τ - r) (-1) r := by simpa using (hasDerivAt_id r).const_sub τ
    have h2 := (h1.pow 2).div_const (2 * σ ^ 2)
    simpa using h2
  rw [h.deriv, show 2 * (τ - r) * (-1) = 2 * (r - τ) by ring, mul_div_mul_left _ _ two_ne_zero]

theorem dat_eq [NeZero N] (i : Fin N) (y : E) : dat a (fun i r => (t i - r) ^ 2 / (2 * σ ^ 2)) (fun _ => 1 / (N : ℝ)) i y =
    -((N * (t i - ⟪a i, y⟫) / σ ^ 2) • a i) := by
  rw [dat, deriv_sq, ← neg_smul]
  congr 1
  rw [one_div_one_div]; ring

theorem cls_eq [NeZero N] (ℓ : ℝ) : cls a (fun i r => (t i - r) ^ 2 / (2 * σ ^ 2)) (fun _ => 1 / (N : ℝ))
    (fun x => -P (x - m₀)) ℓ =
    clp P m₀ a t σ ℓ := by
  funext i y; rw [cls, dat_eq, clv_neg, sub_neg_eq_add, clp]

theorem sco_eq [NeZero N] : sco a (fun i r => (t i - r) ^ 2 / (2 * σ ^ 2)) (fun _ => 1 / (N : ℝ)) (fun x => -P (x - m₀)) =
    one P m₀ a t σ := by
  funext i y; rw [sco, dat_eq, sub_neg_eq_add, one]

theorem tar_eq : tar a (fun i r => (t i - r) ^ 2 / (2 * σ ^ 2)) (fun x => -P (x - m₀)) = score P m₀ a t σ := by
  funext y; rw [tar, score, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [deriv_sq, ← neg_smul]; congr 1; ring

theorem pot_eq : GrowGlmBias.pot a (fun i r => (t i - r) ^ 2 / (2 * σ ^ 2)) (fun x : E => 1 / 2 * ⟪x - m₀, P (x - m₀)⟫) =
    nlp P m₀ a t σ := rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem low (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫) : ∃ lam, 0 < lam ∧ ∀ x, lam * ‖x‖ ^ 2 ≤ ⟪P x, x⟫ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  have c : Continuous fun x => ⟪P x, x⟫ := P.continuous.inner continuous_id
  obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (c.continuousOn (s := Metric.sphere 0 1))
  have u1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine ⟨⟪P u, u⟫, pP u (norm_pos_iff.mp (by rw [u1]; exact one_pos)), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have x0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h : ⟪P u, u⟫ ≤ ⟪P (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫ := hm (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ x0.ne'])
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
  calc _ ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪P x, x⟫) * ‖x‖ ^ 2 := by gcongr
    _ = _ := by field_simp

/-- **The regression is a generalized linear model in the sense of `GrowGlm`.** -/
theorem glm [NeZero N] (sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫) (σ0 : 0 < σ) :
    ∃ α ζ, Glm a (fun i r => (t i - r) ^ 2 / (2 * σ ^ 2)) (fun _ => 1 / (N : ℝ)) (fun i => |t i| / σ ^ 2) (fun _ _ => 1 / σ ^ 2)
      (fun x => 1 / 2 * ⟪x - m₀, P (x - m₀)⟫) (fun x => -P (x - m₀)) (fun _ => ‖P‖) α ζ := by
  obtain ⟨lam, l0, hl⟩ := low pP
  have n0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨lam / 2, ‖P m₀‖ ^ 2 / (2 * lam),
    { w0 := fun _ => by positivity
      w1 := by simp [n0.ne']
      sψ := fun i => ((contDiff_const.sub contDiff_id).pow 2).div_const _
      dψ := fun i => ?_
      c0 := fun i => by positivity
      iψ := fun i r => ?_
      sU := contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ (P.contDiff.comp (contDiff_id.sub contDiff_const)))
      gU := fun x v => ?_
      fp := ?_
      α0 := by positivity
      inw := fun x => ?_ }⟩
  · have h := force_affine ((1 / σ ^ 2) • ContinuousLinearMap.id ℝ ℝ) (-(t i / σ ^ 2))
    have e : deriv (fun r => (t i - r) ^ 2 / (2 * σ ^ 2)) = fun r => ((1 / σ ^ 2) • ContinuousLinearMap.id ℝ ℝ) r +
        -(t i / σ ^ 2) := by
      rw [deriv_sq]; funext r
      change (r - t i) / σ ^ 2 = 1 / σ ^ 2 * r + -(t i / σ ^ 2); ring
    rw [e]
    refine ⟨h.smooth, fun k hk x => (h.bound k hk x).trans (le_of_eq ?_)⟩
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_of_nonneg (by positivity)]
  · rw [deriv_sq]
    have h1 : t i * r ≤ |t i| * |r| := (le_abs_self _).trans (abs_mul _ _).le
    have h2 : 0 ≤ (r ^ 2 - t i * r + |t i| * |r|) / σ ^ 2 := div_nonneg (by nlinarith [sq_nonneg r]) (by positivity)
    have h3 : r * ((r - t i) / σ ^ 2) - -(|t i| / σ ^ 2) * |r| = (r ^ 2 - t i * r + |t i| * |r|) / σ ^ 2 := by ring
    change -(|t i| / σ ^ 2) * |r| ≤ r * ((r - t i) / σ ^ 2)
    linarith
  · have h1 : HasFDerivAt (fun x => x - m₀) (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const m₀
    have h2 : HasFDerivAt (fun x => P (x - m₀)) (P.comp (ContinuousLinearMap.id ℝ E)) x := P.hasFDerivAt.comp x h1
    have h3 := (h1.inner ℝ h2).const_mul (1 / 2 : ℝ)
    rw [h3.fderiv]
    change 1 / 2 * (⟪x - m₀, P v⟫ + ⟪v, P (x - m₀)⟫) = _
    rw [← sP, real_inner_comm v, inner_neg_left]
    rw [real_inner_comm v]
    ring
  · have h := force_affine (-P) (P m₀)
    have e : (fun x => -P (x - m₀)) = fun x => (-P) x + P m₀ := by funext x; rw [map_sub, neg_sub]; change _ = -P x + _; abel
    rw [e]
    exact ⟨h.smooth, fun k hk x => (h.bound k hk x).trans (norm_neg P).le⟩
  · have h1 : ⟪x, -P (x - m₀)⟫ = -⟪P x, x⟫ + ⟪x, P m₀⟫ := by
      rw [map_sub, neg_sub, inner_sub_right, real_inner_comm x (P x)]; ring
    have h2 : ⟪x, P m₀⟫ ≤ ‖x‖ * ‖P m₀‖ := real_inner_le_norm _ _
    have h3 : ‖x‖ * ‖P m₀‖ ≤ lam / 2 * ‖x‖ ^ 2 + ‖P m₀‖ ^ 2 / (2 * lam) := by
      have : lam / 2 * ‖x‖ ^ 2 + ‖P m₀‖ ^ 2 / (2 * lam) - ‖x‖ * ‖P m₀‖ = (lam * ‖x‖ - ‖P m₀‖) ^ 2 / (2 * lam) :=
          by field_simp; ring
      have : 0 ≤ (lam * ‖x‖ - ‖P m₀‖) ^ 2 / (2 * lam) := by positivity
      linarith
    linarith [hl x]

/-! ### The theorems -/

/-- The length `R h ^ (-3/4)` satisfies the two conditions on the clip. -/
theorem clip_length {R : ℝ} (R0 : 0 < R) : (∀ h : ℝ, 0 < h → 0 ≤ R * h ^ (-(3 / 4) : ℝ)) ∧
    Tendsto (fun h : ℝ => h * (R * h ^ (-(3 / 4) : ℝ))) (𝓝[>] 0) (𝓝 0) ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → R ^ 2 ≤ h * (R * h ^ (-(3 / 4) : ℝ)) ^ 2 := by
  refine ⟨fun h h0 => by positivity, ?_, fun h h0 h1 => ?_⟩
  · have c : Tendsto (fun h : ℝ => R * h ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuousAt_rpow_const (0 : ℝ) (1 / 4) (Or.inr (by norm_num))).tendsto.const_mul R)
      rw [zero_rpow (by norm_num), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine c.congr' (eventually_mem_nhdsWithin.mono fun h h0 => ?_)
    have h0 : 0 < h := h0
    have e : h ^ (1 / 4 : ℝ) = h * h ^ (-(3 / 4) : ℝ) := by
      nth_rewrite 2 [← rpow_one h]; rw [← rpow_add h0]; norm_num
    rw [e]; ring
  · have e : h * (h ^ (-(3 / 4) : ℝ)) ^ 2 = h ^ (-(1 / 2) : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul h0.le]
      nth_rewrite 1 [← rpow_one h]; rw [← rpow_add h0]; norm_num
    have k : 1 ≤ h ^ (-(1 / 2) : ℝ) := one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by norm_num)
    calc R ^ 2 = R ^ 2 * 1 := (mul_one _).symm
      _ ≤ R ^ 2 * h ^ (-(1 / 2) : ℝ) := by gcongr
      _ = _ := by rw [← e]; ring

/-- **Bayesian linear regression with clipped data scores.** The algorithm with two halves of `B ≥ 2` uniform draws, the cut
`3/2`, and the data part of every score clipped at the length `R h ^ (-3/4)` has all properties of `GrowTheorem.Bias` for the
posterior: one stationary law for every small step, polynomial moments that are bounded uniformly in the step, and the
expansion of the error with the coefficient of `h²` of the scores without the clip. -/
theorem regression_clip [NeZero N] {B : ℕ} (hB : 2 ≤ B) (sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫)
    (σ0 : 0 < σ)
    {γ R : ℝ} (hγ : 0 < γ) (R0 : 0 < R) :
    GrowTheorem.Bias (fun h => trans h γ (3 / 2) (clp P m₀ a t σ (R * h ^ (-(3 / 4) : ℝ))) (draws B N))
      (volume.tilted fun x => -nlp P m₀ a t σ x) (score P m₀ a t σ) (nB (noise P m₀ a t σ)) (SB (noise P m₀ a t σ)) (draws B N)
          γ := by
  obtain ⟨α, ζ, G⟩ := glm (a := a) (t := t) (m₀ := m₀) sP pP σ0
  obtain ⟨l0, up, lo⟩ := clip_length R0
  have h := glm_clip (J := Fin B) (ν := draws B N) (κ := 3 / 2) G (by norm_num) (by norm_num) hγ l0 up (sq_pos_of_pos R0)
      one_pos lo
    (by rwa [Fintype.card_fin]) (draws_eq B)
  simp only [cls_eq, sco_eq, tar_eq, pot_eq] at h
  exact h

/-- **Bayesian linear regression without a clip.** For batches above a threshold the algorithm has the same properties. -/
theorem regression_large [NeZero N] (sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫) (σ0 : 0 < σ) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → GrowTheorem.Bias (fun h => trans h γ (3 / 2) (one P m₀ a t σ) (draws B N))
      (volume.tilted fun x => -nlp P m₀ a t σ x) (score P m₀ a t σ) (nB (noise P m₀ a t σ)) (SB (noise P m₀ a t σ)) (draws B N)
          γ := by
  obtain ⟨α, ζ, G⟩ := glm (a := a) (t := t) (m₀ := m₀) sP pP σ0
  obtain ⟨J₀, h⟩ := glm_large.{0, 0} (κ := 3 / 2) G (by norm_num) (by norm_num) hγ
  refine ⟨max J₀ 2, fun B hB => ?_⟩
  have h := h (J := Fin B) (draws B N) (by rw [Fintype.card_fin]; exact (le_max_left _ _).trans hB)
    (by rw [Fintype.card_fin]; exact (le_max_right _ _).trans hB) (draws_eq B)
  simp only [sco_eq, tar_eq, pot_eq] at h
  exact h

end model

end RTS.GrowRegression
