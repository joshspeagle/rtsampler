import RTS.Adjusted.OffShell.OffShellJointLimit
import RTS.Bias.RadialTargets.RadialTargetSymmetry
import RTS.Adjusted.FarStarts.FarAdjustedChain

/-!
# The adjusted chain from the mode (paper: `prop:off-shell`(v))

* `en_ray`, `step_ray`: along a ray through the origin every palindromic composition with unit sums has energy error zero.
* `from_mode`: a trajectory of `K` steps from the mode ends at distance `K h` with `W = 0`, for every dimension.
* `draw_stay`, `draw_accept`, `stay_in`: a chain with a test stays at a point for `n` iterations with probability at least `(1 - a)ⁿ`, where `a` is the
  acceptance rate there.
* `pos`: one iteration of the adjusted ray tracer with a full refresh, seen in the position. `ShelChain.pos_fixed` and `ShelChain.position`
  identify it with the position part of the chain of `thm:exactness`.
* `low`, `high`: the acceptance rate for `h → ∞`, `h/√D → 0`.
* `stuck`: if `β₂ > 0` and `θ > 1` or `β₂ < 0` and `θ < 1`, the chain from the mode accepts the first trajectory and then stays for
  any fixed number of iterations with probability close to one (`stuck_law` for the law from the mode).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelMode

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelScale ShelJoint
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

/-! ### Chains with a test -/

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

/-- A chain that leaves a point with a probability of at most `δ` stays there for `n` iterations with probability at least `1 - ε`. -/
theorem pow_close (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ≥0∞, p ≤ ENNReal.ofReal δ → 1 - ENNReal.ofReal ε ≤ (1 - p) ^ n := by
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ n * δ ≤ min ε 1 := ⟨min ε 1 / (n + 1), by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [lt_min ε0 one_pos]⟩
  refine ⟨δ, δ0, fun p a => ?_⟩
  refine le_trans ?_ (pow_le_pow_left' (tsub_le_tsub_left a 1) n)
  rcases le_or_gt δ 1 with h' | h'
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ δ0.le, ← ENNReal.ofReal_sub _ ε0.le, ← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) n
    have e := hδ.trans (min_le_left _ _)
    rw [← sub_eq_add_neg] at this
    linarith
  · have n0 : n = 0 := by
      by_contra hn
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have := hδ.trans (min_le_right _ _)
      nlinarith
    rw [n0, pow_zero]; exact tsub_le_self

/-- A chain that moves from `z` into `S` and then stays at each point of `S` for `n` iterations with probability at least `p` is in `S` after `n + 1`
iterations with probability at least `p`. -/
theorem stay_in {Q : Kernel Z Z} [IsMarkovKernel Q] {S : Set Z} (mS : MeasurableSet S) {z : Z} {p : ℝ≥0∞} {n : ℕ} (a : Q z S = 1)
    (b : ∀ x ∈ S, p ≤ (Q ^ n) x {x}) : p ≤ (Q ^ (n + 1)) z S := by
  rw [add_comm n 1, Kernel.pow_add_apply_eq_lintegral _ 1 n z mS, pow_one]
  calc p = ∫⁻ x in S, p ∂Q z := by rw [setLIntegral_const, a, mul_one]
    _ ≤ ∫⁻ x in S, (Q ^ n) x S ∂Q z :=
        setLIntegral_mono' mS fun x hx => (b x hx).trans (measure_mono (singleton_subset_iff.mpr hx))
    _ ≤ _ := setLIntegral_le_lintegral _ _

end draw

section chain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem meas_acc (T : List Sub) (h : ℝ) : Measurable (ShelLim.acc (E := E) (T.map (scale h))) :=
  (measurable_const.min ((cont_en T continuous_const continuous_id).measurable.neg.exp)).ennreal_ofReal

theorem meas_end (T : List Sub) (h : ℝ) : Measurable fun z : Phase E => (st (fld (scr (L0 : E → ℝ))) (T.map (scale h)) z).1 :=
  (continuous_fst.comp (cont_word T continuous_const continuous_id).1).measurable

/-- One iteration of the adjusted ray tracer with a full refresh, seen in the position: the sub-moves are `T` times `h`. -/
noncomputable def pos (T : List Sub) (h : ℝ) : Kernel E E :=
  ExactChain.draw (unif E) (ShelLim.acc (T.map (scale h))) (fun z => (st (fld (scr (L0 : E → ℝ))) (T.map (scale h)) z).1) Prod.fst
    (meas_acc T h) (meas_end T h) measurable_fst

/-- The trajectory from the mode is accepted, and it ends at distance `K h`. -/
theorem accept_mode {J : Type*} {l : J → List Sub} (hn : 0 < (cod E : ℝ)) (hl : ∀ j, Comp (l j)) {K : ℕ} (ω : Fin K → J) {h : ℝ} (h0 : 0 ≤ h) (u : Dir E) :
    ShelLim.acc ((steps l ω).map (scale h)) ((0 : E), u) = 1 ∧ ‖(st (fld (scr (L0 : E → ℝ))) ((steps l ω).map (scale h)) ((0 : E), u)).1‖ = K * h := by
  obtain ⟨a, b⟩ := from_mode hn hl ω h u
  refine ⟨by rw [ShelLim.acc, a]; simp, ?_⟩
  rw [b, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]

end chain

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- **Rejection.** If `κ = β (r² - m(θ)) > 0`, the acceptance rate is at most `ε` as soon as `h` is large and `h/√D` is small. -/
theorem low (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ}
    (hκ : 0 < β * (r ^ 2 - ShelFlow.mt r θ)) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          rate ((steps l ω).map (scale h)) x ≤ ENNReal.ofReal ε := by
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula hl hβ hκ.ne' (half_pos ε0)
  refine ⟨d, d0, max 1 (-log (ε / 2) / (β * (r ^ 2 - ShelFlow.mt r θ))), zero_lt_one.trans_le (le_max_left _ _), D₀, hD₀,
    fun E _ _ _ _ _ hD K ω x h h0 h1 hx hK => ?_⟩
  have := FarRate.nontriv (hD₀.trans hD)
  exact reject_of hκ ε0 h0 (rate_le _ x) (H E hD K ω x h (zero_lt_one.trans_le ((le_max_left _ _).trans h0)) h1 hx hK)

/-- **Acceptance.** If `κ = β (r² - m(θ)) < 0`, the acceptance rate is at least `1 - ε` as soon as `h/√D` is small. -/
theorem high (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ}
    (hκ : β * (r ^ 2 - ShelFlow.mt r θ) < 0) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ rate ((steps l ω).map (scale h)) x := by
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula hl hβ hκ.ne ε0
  refine ⟨d, d0, D₀, hD₀, fun E _ _ _ _ _ hD K ω x h h0 h1 hx hK => ?_⟩
  have := FarRate.nontriv (hD₀.trans hD)
  exact accept_of hκ ε0 (rate_le _ x) (H E hD K ω x h h0 h1 hx hK)

/-- The sign of `β (θ² - m(θ))` for a start at `r = θ`. -/
theorem sign_mode {β θ : ℝ} (θ0 : 0 < θ) (hs : 0 < β ∧ 1 < θ ∨ β < 0 ∧ θ < 1) : 0 < β * (θ ^ 2 - ShelFlow.mt θ θ) := by
  rcases hs with ⟨hb, ht⟩ | ⟨hb, ht⟩
  · exact mul_pos hb (sub_pos.mpr (lt_of_gt ht (mode θ0 ht.ne')))
  · exact mul_pos_of_neg_of_neg hb (sub_neg.mpr (gt_of_lt θ0 ht (mode θ0 ht.ne)))

/-- **The chain from the mode.** All steps have the constant `β`, and `β > 0`, `θ > 1` or `β < 0`, `θ < 1`. If `h` is large, `h/√D`
small, `K h/√D` close to `θ` and `D` large, then the first iteration from the mode ends at distance `K h`, and from every point at this
distance the chain stays where it is for `n` iterations with probability at least `1 - ε`. -/
theorem stuck (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {θ : ℝ} (θ0 : 0 < θ)
    (hs : 0 < β ∧ 1 < θ ∨ β < 0 ∧ θ < 1) (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          pos (steps l ω) h (0 : E) {x | ‖x‖ = K * h} = 1 ∧
            ∀ x : E, ‖x‖ = K * h → 1 - ENNReal.ofReal ε ≤ (pos (steps l ω) h ^ n) x {x} := by
  obtain ⟨δ, δ0, hδ⟩ := pow_close n ε0
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := low hl hβ (sign_mode θ0 hs) δ0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, fun E _ _ _ _ _ hD K ω h h0 h1 hK => ?_⟩
  have := FarRate.nontriv (hD₀.trans hD)
  exact ⟨draw_accept (meas_acc _ h) (meas_end _ h) (measurableSet_eq_fun measurable_norm measurable_const) 0
      fun u => accept_mode (FarRate.cod_pos (hD₀.trans hD)) hl ω (H0.le.trans h0) u,
    fun x hx => (hδ _ (H E hD K ω x h h0 h1 (by rw [hx]; exact hK) hK)).trans (draw_stay (meas_acc _ h) (meas_end _ h) (fun z => ShelLim.acc_le _ z) x n)⟩

/-- The same for the chain from the mode: after `n + 1` iterations it is at distance `K h`, where the first iteration has put it, with
probability at least `1 - ε`. -/
theorem stuck_law (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {θ : ℝ} (θ0 : 0 < θ)
    (hs : 0 < β ∧ 1 < θ ∨ β < 0 ∧ θ < 1) (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos (steps l ω) h ^ (n + 1)) (0 : E) {x | ‖x‖ = K * h} := by
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := stuck hl hβ θ0 hs n ε0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, fun E _ _ _ _ _ hD K ω h h0 h1 hK => ?_⟩
  have := FarRate.nontriv (hD₀.trans hD)
  have : IsMarkovKernel (pos (E := E) (steps l ω) h) := ExactChain.markov_draw _ _ _ fun z => ShelLim.acc_le _ z
  obtain ⟨a, b⟩ := H E hD K ω h h0 h1 hK
  exact stay_in (measurableSet_eq_fun measurable_norm measurable_const) a b

end RTS.ShelMode
