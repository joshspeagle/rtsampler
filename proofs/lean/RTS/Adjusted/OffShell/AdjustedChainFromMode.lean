import RTS.Adjusted.OffShell.OffShellJointLimit
import RTS.Bias.RadialTargets.RadialTargetSymmetry
import RTS.Adjusted.FarStarts.FarAdjustedChain

/-!
# The adjusted chain from the mode (paper: `prop:off-shell`(v))

* `en_ray`, `step_ray`: along a ray through the origin every palindromic composition with unit sums has energy error zero.
* `from_mode`: a trajectory of `K` steps from the mode ends at distance `K h` with `W = 0`, for every dimension.
* `pos`: one iteration of the adjusted ray tracer with a full refresh, seen in the position. It is the position part of the chain
  of `thm:exactness` (`adjusted`).
* `low`, `high`: the acceptance rate for `h → ∞`, `h/√D → 0`.
* `stuck`: if `β₂ > 0` and `θ > 1` or `β₂ < 0` and `θ < 1`, the chain from the mode accepts the first trajectory and then stays for
  any fixed number of iterations with probability close to one.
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

theorem markov (hD : 2 ≤ Module.finrank ℝ E) (T : List Sub) (h : ℝ) : IsMarkovKernel (pos (E := E) T h) := by
  haveI := FarRate.nontriv hD
  exact ExactChain.markov_draw _ _ _ (fun z => ShelLim.acc_le _ z)

/-- A rejected trajectory leaves the position where it is. -/
theorem stay (hD : 2 ≤ Module.finrank ℝ E) (T : List Sub) (h : ℝ) (x : E) : 1 - rate (T.map (scale h)) x ≤ pos T h x {x} := by
  haveI := FarRate.nontriv hD
  have ma : Measurable fun u : Dir E => ShelLim.acc (T.map (scale h)) (x, u) := (meas_acc T h).comp measurable_prodMk_left
  have fin : ∫⁻ u, ShelLim.acc (T.map (scale h)) (x, u) ∂unif E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le _ x)
  have e : 1 - rate (T.map (scale h)) x = ∫⁻ u, (1 - ShelLim.acc (T.map (scale h)) (x, u)) ∂unif E := by
    rw [lintegral_sub ma fin (.of_forall fun u => ShelLim.acc_le _ _), lintegral_one, measure_univ]; rfl
  rw [e, ← lintegral_indicator_one (measurableSet_singleton x), pos,
    ExactChain.lintegral_draw _ _ _ (measurable_one.indicator (measurableSet_singleton x))]
  refine lintegral_mono fun u => ?_
  simp only [indicator_of_mem (mem_singleton x), Pi.one_apply, mul_one]
  exact le_add_self

theorem stay_pow (hD : 2 ≤ Module.finrank ℝ E) (T : List Sub) (h : ℝ) (x : E) (n : ℕ) :
    (1 - rate (T.map (scale h)) x) ^ n ≤ (pos T h ^ n) x {x} := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : ℝ≥0∞) ≤ (Kernel.id : Kernel E E) x {x}
    rw [Kernel.id_apply, dirac_apply' _ (measurableSet_singleton x)]; simp
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton x), pow_succ, mul_comm]
    calc (1 - rate (T.map (scale h)) x) * (1 - rate (T.map (scale h)) x) ^ n ≤ pos T h x {x} * (pos T h ^ n) x {x} := by
          gcongr; exact stay hD T h x
      _ = ∫⁻ y in {x}, pos T h y {x} ∂(pos T h ^ n) x :=
          (lintegral_singleton (μ := (pos T h ^ n) x) (fun y => pos T h y {x}) x).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The first iteration from the mode ends at distance `K h` with probability one. -/
theorem first (hD : 2 ≤ Module.finrank ℝ E) {J : Type*} {l : J → List Sub} (hl : ∀ j, Comp (l j)) {K : ℕ} (ω : Fin K → J) {h : ℝ}
    (h0 : 0 ≤ h) : pos (steps l ω) h (0 : E) {x | ‖x‖ = K * h} = 1 := by
  haveI := FarRate.nontriv hD
  have mS : MeasurableSet {x : E | ‖x‖ = K * h} := measurableSet_eq_fun measurable_norm measurable_const
  rw [← lintegral_indicator_one mS, pos, ExactChain.lintegral_draw _ _ _ (measurable_one.indicator mS)]
  have pt : ∀ u : Dir E, ShelLim.acc ((steps l ω).map (scale h)) ((0 : E), u) * {x : E | ‖x‖ = K * h}.indicator 1
      (st (fld (scr (L0 : E → ℝ))) ((steps l ω).map (scale h)) ((0 : E), u)).1 +
      (1 - ShelLim.acc ((steps l ω).map (scale h)) ((0 : E), u)) * {x : E | ‖x‖ = K * h}.indicator 1 ((0 : E), u).1 = 1 := fun u => by
    obtain ⟨a, b⟩ := from_mode (FarRate.cod_pos hD) hl ω h u
    have a1 : ShelLim.acc ((steps l ω).map (scale h)) ((0 : E), u) = 1 := by rw [ShelLim.acc, a]; simp
    have b1 : (K * h) • (u : E) ∈ {x : E | ‖x‖ = K * h} := by
      rw [mem_setOf_eq, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [a1, b, indicator_of_mem b1]; simp
  simp only [pt]
  simp

/-- `pos` is the position part of a full refresh followed by the adjusted chain of `thm:exactness`, for palindromic lists. -/
theorem adjusted {T : List Sub} (hT : T.reverse = T) (h : ℝ) : ∃ (m : ℕ) (t : Fin m → Sub) (_ : ∀ i, t (Fin.rev i) = t i)
    (_ : MeasurePreserving (fun ω : Fin m → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ())),
    List.ofFn t = T.map (scale h) ∧ ∃ H : Paired (rho (L0 : E → ℝ)) (dirac fun _ : Fin m => ())
      (fun ω => Sampler.run (fun _ : Unit => fld (scr (L0 : E → ℝ))) (List.ofFn fun i => (t i, ω i))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L0 (fun _ : Unit => fld (scr (L0 : E → ℝ))) (List.ofFn fun i => (t i, ω i))), ∀ (_ : Nontrivial E) (z : Phase E),
      ((ExactChain.adjusted H ∘ₖ LargeRadialChain.refr (unif E)) z).map Prod.fst = pos T h z.1 := by
  obtain ⟨w, hw⟩ : ∃ w, w = T.map (scale h) := ⟨_, rfl⟩
  have rv : w.reverse = w := by rw [hw, ← List.map_reverse, hT]
  let t : Fin w.length → Sub := fun i => w.get i
  have ht : ∀ i, t (Fin.rev i) = t i := fun i => by
    have a : (Fin.rev i).1 = w.length - 1 - i.1 := by rw [Fin.val_rev]; omega
    have h1 : i.1 < w.reverse.length := by rw [List.length_reverse]; exact i.2
    have b : w.reverse[i.1] = w[(Fin.rev i).1] := by rw [List.getElem_reverse]; simp only [a]
    have c : w.reverse[i.1] = w[i.1] := by simp only [rv]
    simp only [t, List.get_eq_getElem]
    rw [← b, c]
  have mr : Measurable fun ω : Fin w.length → Unit => ω ∘ Fin.rev :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.rev i)
  have hω : MeasurePreserving (fun ω : Fin w.length → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ()) :=
    ⟨mr, Measure.map_dirac' mr _⟩
  have e0 : List.ofFn t = w := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [t]
  have e3 : (List.ofFn fun i => (t i, ())) = w.map fun m => (m, ()) := by
    calc (List.ofFn fun i => (t i, ())) = (List.ofFn t).map fun m => (m, ()) := by rw [List.map_ofFn]; rfl
      _ = _ := by rw [e0]
  have cf : Continuous (fld (scr (L0 : E → ℝ))) := by
    unfold fld; rw [ShadowGauss.scr_L0]; fun_prop
  have mg : Measurable fun p : E × Unit => (fun _ : Unit => fld (scr (L0 : E → ℝ))) p.2 p.1 := cf.measurable.comp measurable_fst
  have mL : Measurable (L0 : E → ℝ) := by unfold L0; fun_prop
  have H : Paired (rho (L0 : E → ℝ)) (dirac fun _ : Fin w.length => ())
      (fun ω => Sampler.run (fun _ : Unit => fld (scr (L0 : E → ℝ))) (List.ofFn fun i => (t i, ω i))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => energy L0 (fun _ : Unit => fld (scr (L0 : E → ℝ))) (List.ofFn fun i => (t i, ω i))) := ray_paired mg mL ht hω
  have e1 : ∀ p : Phase E, ShelLim.acc (T.map (scale h)) p =
      ENNReal.ofReal (min 1 (exp (-energy L0 (fun _ : Unit => fld (scr (L0 : E → ℝ))) (List.ofFn fun i => (t i, ())) p))) := fun p => by
    rw [e3, hw]; rfl
  have e2 : ∀ p : Phase E, (st (fld (scr (L0 : E → ℝ))) (T.map (scale h)) p).1 =
      (Sampler.run (fun _ : Unit => fld (scr (L0 : E → ℝ))) (List.ofFn fun i => (t i, ())) p).1 := fun p => by
    rw [e3, hw]; rfl
  refine ⟨w.length, t, ht, hω, e0.trans hw, H, fun hD z => ?_⟩
  exact LargeRadialChain.position_law H (fun z => rfl) (meas_acc T h) (meas_end T h) e1 e2 z

end chain

section rates

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- **Rejection.** If `κ = β (r² - m(θ)) > 0`, the acceptance rate is at most `ε` as soon as `h` is large and `h/√D` is small. -/
theorem low (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ}
    (hκ : 0 < β * (r ^ 2 - ShelFlow.mt r θ)) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          rate ((steps l ω).map (scale h)) x ≤ ENNReal.ofReal ε := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = β * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula hl hβ hκ.ne' (half_pos ε0)
  rw [← hk] at hκ H
  refine ⟨d, d0, max 1 (-log (ε / 2) / κ), by positivity, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  haveI := FarRate.nontriv (hD₀.trans hD)
  have hp : 1 ≤ h := (le_max_left _ _).trans h0
  have a := (abs_le.mp (H E hD K ω x h (by linarith) h1 hx hK)).2
  have b : exp (-(h ^ 2 * κ)) ≤ ε / 2 := by
    have c := (le_max_right 1 (-log (ε / 2) / κ)).trans h0
    rw [div_le_iff₀ hκ] at c
    calc exp (-(h ^ 2 * κ)) ≤ exp (log (ε / 2)) := exp_le_exp.mpr (by nlinarith [mul_pos hκ hκ, mul_nonneg hκ.le (by nlinarith : 0 ≤ h ^ 2 - h)])
      _ = ε / 2 := exp_log (by positivity)
  have c : (rate ((steps l ω).map (scale h)) x).toReal ≤ ε := by
    have := min_le_right 1 (exp (-(h ^ 2 * κ)))
    linarith
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le ((steps l ω).map (scale h)) x))]
  exact ENNReal.ofReal_le_ofReal c

/-- **Acceptance.** If `κ = β (r² - m(θ)) < 0`, the acceptance rate is at least `1 - ε` as soon as `h/√D` is small. -/
theorem high (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ}
    (hκ : β * (r ^ 2 - ShelFlow.mt r θ) < 0) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ rate ((steps l ω).map (scale h)) x := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = β * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula hl hβ hκ.ne ε0
  rw [← hk] at hκ H
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  haveI := FarRate.nontriv (hD₀.trans hD)
  have a := (abs_le.mp (H E hD K ω x h h0 h1 hx hK)).1
  rw [min_eq_left (one_le_exp (by nlinarith [sq_nonneg h]))] at a
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ε0.le,
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le ((steps l ω).map (scale h)) x))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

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
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ n * δ ≤ min ε 1 := ⟨min ε 1 / (n + 1), by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [lt_min ε0 one_pos]⟩
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := low hl hβ (sign_mode θ0 hs) δ0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K ω h h0 h1 hK
  have hD2 := hD₀.trans hD
  refine ⟨first hD2 hl ω (H0.le.trans h0), fun x hx => ?_⟩
  have a := H E hD K ω x h h0 h1 (by rw [hx]; exact hK) hK
  refine le_trans ?_ (stay_pow hD2 (steps l ω) h x n)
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
  refine ⟨d, d0, H₀, H0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K ω h h0 h1 hK
  obtain ⟨a, b⟩ := H E hD K ω h h0 h1 hK
  have mS : MeasurableSet {x : E | ‖x‖ = K * h} := measurableSet_eq_fun measurable_norm measurable_const
  haveI := markov (hD₀.trans hD) (steps l ω) h
  rw [add_comm n 1, Kernel.pow_add_apply_eq_lintegral (pos (steps l ω) h) 1 n (0 : E) mS, pow_one]
  calc 1 - ENNReal.ofReal ε = ∫⁻ x in {x : E | ‖x‖ = K * h}, (1 - ENNReal.ofReal ε) ∂pos (steps l ω) h (0 : E) := by
        rw [setLIntegral_const, a, mul_one]
    _ ≤ ∫⁻ x in {x : E | ‖x‖ = K * h}, (pos (steps l ω) h ^ n) x {x | ‖x‖ = K * h} ∂pos (steps l ω) h (0 : E) := by
        refine setLIntegral_mono' mS fun x hx => (b x hx).trans (measure_mono ?_)
        intro y hy; rw [mem_singleton_iff.mp hy]; exact hx
    _ ≤ _ := setLIntegral_le_lintegral _ _

end rates

end RTS.ShelMode
