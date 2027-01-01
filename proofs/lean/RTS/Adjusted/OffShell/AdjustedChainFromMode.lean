import RTS.Adjusted.OffShell.OffShellJointLimit
import RTS.Bias.RadialTargets.RadialTargetSymmetry
import RTS.Adjusted.FarStarts.FarAdjustedChain

/-!
# The first trajectory from the mode (paper: `prop:off-shell`(v))

* `en_ray`, `step_ray`: along a ray through the origin every palindromic composition with unit sums has energy error zero.
* `from_mode`: a trajectory of `K` steps from the mode ends at distance `K h` with `W = 0`, for every dimension.
* `draw_stay`, `draw_accept`: a chain with a test stays at a point for `n` iterations with probability at least `(1 - a)ⁿ`, where `a` is the
  acceptance rate there, and it moves with probability one if it accepts every move.
* `accept_mode`: the trajectory from the mode is accepted.
* `sign_mode`: after the first trajectory from the mode `β (θ² - m(θ)) > 0` if `β > 0` and `θ > 1` or `β < 0` and `θ < 1`.

For `β (r² - m(θ)) > 0` the bound for the acceptance rate is `ShelNext.reject_rate`, and the chain that stays is in
`RTS/Paper/RayTracer/StartAtMode.lean`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelMode

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelJoint
open ShadowWord (path path_append path_reverse)
open ShadowMain (path_sums)
open GaussianStart (L0)

section ray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem fld_ray (c : ℝ) (u : Dir E) : fld (scr (L0 : E → ℝ)) (c • (u : E)) = (-((cod E : ℝ)⁻¹ * c)) • (u : E) := by
  rw [fld, ShadowGauss.scr_L0, smul_neg, smul_smul, neg_smul]

theorem st_ray0 (T : List Sub) (c : ℝ) (u : Dir E) :
    st (fld (scr (L0 : E → ℝ))) T (c • (u : E), u) = ((c + dsum T) • (u : E), u) :=
  BiasRadial.st_ray (fun c u => ⟨_, fld_ray c u⟩) T c u

theorem L0_ray (a b : ℝ) (u : Dir E) : (L0 : E → ℝ) (a • (u : E)) - L0 (b • (u : E)) = (a ^ 2 - b ^ 2) / 2 := by
  rw [L0, L0, norm_smul, norm_smul, norm_dir, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

/-- The energy error along a ray through the origin. -/
theorem en_ray (hn : 0 < (cod E : ℝ)) (T : List Sub) (a : ℝ) (u : Dir E) : en (L0 : E → ℝ) T (a • (u : E), u) =
    ((a + (path T).p) ^ 2 - a ^ 2) / 2 - (a * (path T).r + (path T).M) := by
  induction T generalizing a with
  | nil => simp [en_nil, path]
  | cons m T ih =>
    obtain ⟨p1, p2, p3⟩ := path_append [m] T
    rw [List.singleton_append] at p1 p2 p3
    rw [← List.singleton_append, en_append, st_ray0, ih, List.singleton_append, p1, p2, p3]
    have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
    cases m with
    | drift d =>
      have e : en (L0 : E → ℝ) [Sub.drift d] (a • (u : E), u) = ((a + d) ^ 2 - a ^ 2) / 2 := by
        rw [en, st_ray0, L0_ray]; simp [lt, tot, lz, dsum]
      rw [e]; simp [path, ShadowWord.Path.add, dsum]; ring
    | kick b =>
      have e : en (L0 : E → ℝ) [Sub.kick b] (a • (u : E), u) = -(a * b) := by
        have z : lt (fld (scr (L0 : E → ℝ))) [Sub.kick b] (a • (u : E), u) = -(b * ((cod E : ℝ)⁻¹ * a)) := by
          have : lt (fld (scr (L0 : E → ℝ))) [Sub.kick b] (a • (u : E), u) =
              log (ZK (b • fld (scr (L0 : E → ℝ)) (a • (u : E))) u) + 0 := rfl
          rw [this, fld_ray, smul_smul, RadialLaw.ZK_axis (norm_dir u), uu, one_mul, cosh_add_sinh, log_exp]; ring
        rw [en, st_ray0, z, L0_ray]; simp [dsum]; field_simp
      rw [e]; simp [path, ShadowWord.Path.add, dsum]; ring

theorem path_scale (h : ℝ) (T : List Sub) : (path (T.map (scale h))).p = h * (path T).p ∧ (path (T.map (scale h))).r = h * (path T).r ∧
    (path (T.map (scale h))).M = h ^ 2 * (path T).M := by
  induction T with
  | nil => simp [path]
  | cons m T ih =>
    obtain ⟨a1, a2, a3⟩ := path_append [m] T
    obtain ⟨b1, b2, b3⟩ := path_append [scale h m] (T.map (scale h))
    rw [List.singleton_append] at a1 a2 a3 b1 b2 b3
    rw [List.map_cons, a1, a2, a3, b1, b2, b3, ih.1, ih.2.1, ih.2.2]
    cases m <;> simp only [path, scale, List.foldl_cons, List.foldl_nil, ShadowWord.Path.add] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

/-- One step along a ray. -/
theorem step_ray (hn : 0 < (cod E : ℝ)) {l : List Sub} (hl : Comp l) (h a : ℝ) (u : Dir E) :
    en (L0 : E → ℝ) (l.map (scale h)) (a • (u : E), u) = 0 := by
  obtain ⟨c1, c2, c3⟩ := path_scale h l
  obtain ⟨-, -, d⟩ := path_reverse l
  obtain ⟨e1, e2⟩ := path_sums l
  rw [hl.pal, e1, e2, hl.ds, hl.ks] at d
  rw [en_ray hn, c1, c2, c3, e1, e2, hl.ds, hl.ks, show (path l).M = 1 / 2 by linarith]
  ring

variable {J : Type*} {l : J → List Sub}

theorem list_ray (hn : 0 < (cod E : ℝ)) (hl : ∀ j, Comp (l j)) (h : ℝ) (w : List J) (a : ℝ) (u : Dir E) :
    en (L0 : E → ℝ) (mw l h w) (a • (u : E), u) = 0 ∧
      st (fld (scr (L0 : E → ℝ))) (mw l h w) (a • (u : E), u) = ((a + w.length * h) • (u : E), u) := by
  induction w generalizing a with
  | nil => simp [mw_nil, en_nil, st_ray0, dsum]
  | cons j w ih =>
    obtain ⟨i1, i2⟩ := ih (a + h)
    have s : st (fld (scr (L0 : E → ℝ))) ((l j).map (scale h)) (a • (u : E), u) = ((a + h) • (u : E), u) := by
      rw [st_ray0, BiasRadial.dsum_scale, (hl j).ds, mul_one]
    rw [mw_cons, en_append, st_append, s, i1, i2, step_ray hn (hl j)]
    refine ⟨by ring, ?_⟩
    rw [List.length_cons]; congr 2; push_cast; ring

/-- **The trajectory from the mode**: it is straight, it has length `K h`, and its energy error is zero. -/
theorem from_mode (hn : 0 < (cod E : ℝ)) (hl : ∀ j, Comp (l j)) {K : ℕ} (ω : Fin K → J) (h : ℝ) (u : Dir E) :
    en (L0 : E → ℝ) ((steps l ω).map (scale h)) ((0 : E), u) = 0 ∧
      st (fld (scr (L0 : E → ℝ))) ((steps l ω).map (scale h)) ((0 : E), u) = ((K * h) • (u : E), u) := by
  have := list_ray hn hl h (List.ofFn ω) 0 u
  rwa [zero_smul, zero_add, List.length_ofFn, ← steps_scale] at this

end ray

/-! ### The sign after the first trajectory -/

section draw

variable {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B] {Ξ : Measure B} [IsProbabilityMeasure Ξ] {a : Z × B → ℝ≥0∞} {f : Z × B → Z}

/-- A chain that accepts its moves from `z` with the rate `∫ a` is still at `z` after `n` iterations with probability at least `(1 - ∫ a)ⁿ`. -/
theorem draw_stay [MeasurableSingletonClass Z] (ha : Measurable a) (hf : Measurable f) (a1 : ∀ p, a p ≤ 1) (z : Z) (n : ℕ) :
    (1 - ∫⁻ b, a (z, b) ∂Ξ) ^ n ≤ (ExactChain.draw Ξ a f Prod.fst ha hf measurable_fst ^ n) z {z} := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ExactChain.draw Ξ a f Prod.fst ha hf measurable_fst := ⟨_, rfl⟩
  have one : 1 - ∫⁻ b, a (z, b) ∂Ξ ≤ Q z {z} := by
    have ma : Measurable fun b => a (z, b) := ha.comp measurable_prodMk_left
    have fi : ∫⁻ b, a (z, b) ∂Ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun b => a1 (z, b)).trans (by simp))
    have e : 1 - ∫⁻ b, a (z, b) ∂Ξ = ∫⁻ b, (1 - a (z, b)) ∂Ξ := by
      rw [lintegral_sub ma fi (.of_forall fun b => a1 _), lintegral_one, measure_univ]
    rw [e, ← lintegral_indicator_one (measurableSet_singleton z), hQ,
      ExactChain.lintegral_draw _ _ _ (measurable_one.indicator (measurableSet_singleton z))]
    refine lintegral_mono fun b => ?_
    simp only [indicator_of_mem (mem_singleton z), Pi.one_apply, mul_one]
    exact le_add_self
  rw [← hQ]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : ℝ≥0∞) ≤ (Kernel.id : Kernel Z Z) z {z}
    rw [Kernel.id_apply, dirac_apply' _ (measurableSet_singleton z)]; simp
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton z), pow_succ, mul_comm]
    calc _ ≤ Q z {z} * (Q ^ n) z {z} := mul_le_mul' one ih
      _ = ∫⁻ y in {z}, Q y {z} ∂(Q ^ n) z := (lintegral_singleton (μ := (Q ^ n) z) (fun y => Q y {z}) z).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- A chain that accepts every move from `z` and moves into `S` is in `S` after one iteration. -/
theorem draw_accept (ha : Measurable a) (hf : Measurable f) {S : Set Z} (mS : MeasurableSet S) (z : Z) (H : ∀ b, a (z, b) = 1 ∧ f (z, b) ∈ S) :
    ExactChain.draw Ξ a f Prod.fst ha hf measurable_fst z S = 1 := by
  rw [← lintegral_indicator_one mS, ExactChain.lintegral_draw _ _ _ (measurable_one.indicator mS)]
  have pt : ∀ b, a (z, b) * S.indicator 1 (f (z, b)) + (1 - a (z, b)) * S.indicator 1 (z, b).1 = 1 := fun b => by
    rw [(H b).1, indicator_of_mem (H b).2]; simp
  simp only [pt]
  simp

end draw

section chain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The trajectory from the mode is accepted, and it ends at distance `K h`. -/
theorem accept_mode {J : Type*} {l : J → List Sub} (hn : 0 < (cod E : ℝ)) (hl : ∀ j, Comp (l j)) {K : ℕ} (ω : Fin K → J) {h : ℝ} (h0 : 0 ≤ h) (u : Dir E) :
    ShelLim.acc ((steps l ω).map (scale h)) ((0 : E), u) = 1 ∧ ‖(st (fld (scr (L0 : E → ℝ))) ((steps l ω).map (scale h)) ((0 : E), u)).1‖ = K * h := by
  obtain ⟨a, b⟩ := from_mode hn hl ω h u
  refine ⟨by rw [ShelLim.acc, a]; simp, ?_⟩
  rw [b, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]

end chain

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- The sign of `β (θ² - m(θ))` for a start at `r = θ`. -/
theorem sign_mode {β θ : ℝ} (θ0 : 0 < θ) (hs : 0 < β ∧ 1 < θ ∨ β < 0 ∧ θ < 1) : 0 < β * (θ ^ 2 - ShelFlow.mt θ θ) := by
  rcases hs with ⟨hb, ht⟩ | ⟨hb, ht⟩
  · exact mul_pos hb (sub_pos.mpr (lt_of_gt ht (mode θ0 ht.ne')))
  · exact mul_pos_of_neg_of_neg hb (sub_neg.mpr (gt_of_lt θ0 ht (mode θ0 ht.ne)))

end RTS.ShelMode
