import RTS.Models.ModelAlgorithm.ExponentialGrowthPosteriors

/-!
# Scores of linear growth (paper: `thm:models`)

The targets of `thm:growth` have scores with bounded derivatives that point inward far out. `model` shows that they are models, and
`split` that their scores satisfy the assumptions of the theorem. `linear` is the theorem for Algorithm 2 with the explicit check on
these targets: it holds for every even batch size `B ≥ 4`, without a condition on the size of the noise and without shortened scores.
`regression` is Bayesian linear regression.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlRunLin

open MdlDefs ChainBounds GrowMain MdlNetBase MdlRunBatch MdlRunMain MdlRunRadius MdlRunGrow CutSharp BatchVar GrowGlm
open GrowRegression (nlp one glm sco_eq pot_eq draws_eq)
open GrowGlmBias (pot_smooth pot_grad tar_force sco_force tar_inw sco_mean)

universe v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s f : E → E} {S₀ M : ℕ → ℝ} {α ζ : ℝ}

/-- A field with bounded derivatives is slow relative to every function relative to which the distance from the origin is slow. -/
theorem force_sm {V : E → ℝ} (hV : ∀ x, 0 ≤ V x) (n : Sl V fun x : E => ‖x‖) (h : Force f M) : Sm V f :=
  Sm.of_iter hV h.smooth fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · refine ((Sl.const hV (‖f 0‖ + M 1)).mul ((Sl.const hV 1).add n)).mono fun x => ?_
      rw [norm_iteratedFDeriv_zero, abs_norm]
      exact (force_grow h x).trans (le_abs_self _)
    · refine (Sl.const hV (M i)).mono fun x => ?_
      rw [abs_norm]
      exact (h.bound i i0 x).trans (le_abs_self _)

/-- The derivatives of such a field grow at most exponentially. -/
theorem force_ge (h : Force f M) : Ge f := Ge.of_iter h.smooth fun i => by
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · refine ((El.const (‖f 0‖ + M 1)).mul ((El.const 1).add El.norm)).mono fun x => ?_
    rw [norm_iteratedFDeriv_zero, abs_norm]
    exact (force_grow h x).trans (le_abs_self _)
  · refine (El.const (M i)).mono fun x => ?_
    rw [abs_norm]
    exact (h.bound i i0 x).trans (le_abs_self _)

/-- **The targets of `thm:growth` are models** with the field `F x = x`, after a constant has been added to the potential. All
derivatives of the score `s` are bounded, and `⟪x, s x⟫ ≤ -α |x|² + ζ`. -/
theorem model (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → Model (fun x => U x + c) (fun x => x) ∧ ∀ x, 3 / 8 * α * ‖x‖ ^ 2 ≤ U x + c := by
  obtain ⟨c₁, CU, -, h1⟩ := pot hU gr hs α0 inw
  refine ⟨c₁ + 1, fun c hc => ?_⟩
  have low : ∀ x, 3 / 8 * α * ‖x‖ ^ 2 ≤ U x + c := fun x => by linarith [(h1 x).1]
  have o : ∀ x, 1 ≤ U x + c := fun x => by
    have h2 := (h1 x).1
    have : 0 ≤ 3 / 8 * α * ‖x‖ ^ 2 := by positivity
    linarith
  have hV : ∀ x, 0 ≤ U x + c := fun x => zero_le_one.trans (o x)
  have n : Sl (fun x => U x + c) fun x : E => ‖x‖ :=
    Sl.of_sq hV (c := 3 / 8 * α) (C := 0) (by positivity) fun x => by linarith [low x]
  have sd : Sm (fun x => U x + c) (fderiv ℝ fun x => U x + c) := by
    have e : (fderiv ℝ fun x => U x + c) = fun x => (-(innerSL ℝ) : E →L[ℝ] E →L[ℝ] ℝ) (s x) := by
      funext x; ext u
      rw [fderiv_add_const, gr]; rfl
    rw [e]
    exact Sm.clm hV _ (force_sm hV n hs)
  have sm : Sm (fun x => U x + c) fun x => U x + c := Sm.of_iter hV (hU.add contDiff_const) fun i => by
    rcases i with _ | i
    · refine (Sl.self hV).mono fun x => ?_
      rw [norm_iteratedFDeriv_zero, abs_norm, norm_eq_abs]
    · refine (sd.iter i).mono fun x => ?_
      rw [norm_iteratedFDeriv_fderiv]
  refine ⟨model_of sm o (c := 3 / 8 * α) (C := |ζ|) (by positivity) (fun x => by linarith [low x, abs_nonneg ζ]) ⟨1, fun x y => by simp⟩
    (fun x => (real_inner_self_eq_norm_sq x).ge) (fun K => ⟨1 + |K|, fun x hx => ?_⟩) fun x => ?_, low⟩
  · rw [real_inner_self_eq_norm_sq] at hx
    nlinarith [norm_nonneg x, le_abs_self K, abs_nonneg K, sq_nonneg (‖x‖ - 1)]
  · rw [fderiv_add_const, gr, real_inner_self_eq_norm_sq, real_inner_comm]
    have h2 := inw x
    have h3 := le_abs_self ζ
    have h4 := mul_nonneg α0.le (sq_nonneg ‖x‖)
    linarith

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {g : ι → E → E} {Sg : ι → ℕ → ℝ}

/-- The scores of the data points of such a target satisfy the assumptions of the theorem. -/
theorem split {c : ℝ} (hM : Model (fun x => U x + c) fun x => x) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hg : ∀ i, Force (g i) (Sg i)) (mean : ∀ y, ∑ i, w i • g i y = s y) :
    Split (fun x => U x + c) (fun x => x) w g := by
  have hV : ∀ x, 0 ≤ U x + c := fun x => zero_le_one.trans (hM.one x)
  have n : Sl (fun x => U x + c) fun x : E => ‖x‖ := fun θ hθ => by
    obtain ⟨A, hA⟩ := hM.pos θ hθ
    refine ⟨|A|, abs_nonneg A, fun x => ?_⟩
    rw [abs_norm]
    exact (hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (exp_pos _).le)
  refine ⟨hM, w0, w1, fun x u => by rw [fderiv_add_const, gr, mean], fun i => (hg i).smooth, fun i k θ hθ => ?_⟩
  obtain ⟨A, -, hA⟩ := (force_sm hV n (hg i)).iter k θ hθ
  exact ⟨A, fun x => (le_abs_self _).trans (hA x)⟩

variable {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {γ κ K : ℝ}

/-- **Algorithm 2 with the explicit check, for scores that grow linearly.** The assumptions on the target and on the scores are those of
`thm:growth`. The batch size is any even number `B ≥ 4`, there is no condition on the size of the noise, and no score is shortened. -/
theorem linear (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hg : ∀ i, Force (g i) (Sg i))
    (mean : ∀ y, ∑ i, w i • g i y = s y) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ)
    (K0 : 0 < K) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ z₀ : E × E,
      Works.{v} (fun x => U x + c) (fun x => ‖x‖ ^ 2) w g ν γ κ (radius K) z₀ := by
  obtain ⟨c₀, H⟩ := model hU gr hs α0 inw
  refine ⟨c₀, fun c hc z₀ => ?_⟩
  obtain ⟨hM, low⟩ := H c hc
  exact models_ge (split hM gr w0 w1 hg mean) (fun i => force_ge (hg i)) (ρ := 3 / 8 * α) (C := 0) (by positivity)
    (fun x => by linarith [low x]) hN hν γ0 κ0 K0 z₀

/-- **Bayesian linear regression** with the explicit check, for every even batch size `B ≥ 4`. The algorithm uses two halves of
`B / 2 ≥ 2` uniform draws and the cut `3 / 2`. -/
theorem regression {N : ℕ} [NeZero N] {P : E →L[ℝ] E} {m₀ : E} {a : Fin N → E} {t : Fin N → ℝ} {σ : ℝ} {B : ℕ} (hB : 2 ≤ B)
    (sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫) (σ0 : 0 < σ) (γ0 : 0 < γ) (K0 : 0 < K) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → ∀ z₀ : E × E, Works.{v} (fun x => nlp P m₀ a t σ x + c) (fun x => ‖x‖ ^ 2) (fun _ => 1 / (N : ℝ))
      (one P m₀ a t σ) (GrowRegression.draws B N) γ (3 / 2) (radius K) z₀ := by
  obtain ⟨α, ζ, G⟩ := glm (a := a) (t := t) (m₀ := m₀) sP pP σ0
  obtain ⟨S₀, F₀⟩ := tar_force G
  choose S₁ F₁ using sco_force G
  have h := linear (J := Fin B) (κ := 3 / 2) (ν := GrowRegression.draws B N) (K := K) (pot_smooth G) (pot_grad G) F₀ (half_pos G.α0)
    (tar_inw G) (fun i => (G.w0 i).le) G.w1 F₁ (sco_mean G) (by rwa [Fintype.card_fin]) (draws_eq B) γ0 (by norm_num) K0
  simp only [sco_eq, pot_eq] at h
  exact h

end RTS.MdlRunLin
