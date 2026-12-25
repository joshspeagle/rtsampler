import RTS.Adjusted.OffShell.OffShellCompositions

/-!
# The adjusted chain with a random choice of the scheme (paper: `prop:off-shell`(iii), (v))

A trajectory draws the compositions `ω` of its `K` steps from a law `Ξ`, independently of the state.

* `paired`: the trajectories satisfy the conditions of `thm:exactness` for every `Ξ` that is invariant under reversal, for example
  independent choices.
* `pos`: one iteration of the adjusted ray tracer with a full refresh, seen in the position. `position`: it is the position part of
  a full refresh followed by the adjusted chain of `thm:exactness`.
* `formula`, `low`, `high`: the acceptance rate for independent choices is `min 1 (exp (-h² κ)) + o(1)` with
  `κ = β̄ (r² - m(θ)) ≠ 0`.
* `first`, `stuck`: the chain from the mode.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelChain

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList
open GaussianStart (L0)

/-! ### Pairing -/

section pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] {l : J → List Sub} {K : ℕ}

omit [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem steps_rev (hl : ∀ j, Comp (l j)) (h : ℝ) (ω : Fin K → J) :
    (steps l (ω ∘ Fin.rev)).map (scale h) = ((steps l ω).map (scale h)).reverse := by
  have e : List.ofFn (ω ∘ Fin.rev) = (List.ofFn ω).reverse := by
    apply List.ext_getElem <;> simp [Fin.rev]
    intro i h1
    congr 2; omega
  have e2 : List.reverse ∘ l = l := funext fun j => (hl j).pal
  rw [← List.map_reverse, steps, steps, e, List.reverse_flatMap, e2]

theorem cont_fld : Continuous (fld (scr (L0 : E → ℝ))) := by unfold fld; rw [scr_L0]; fun_prop

theorem meas_L0 : Measurable (L0 : E → ℝ) := by unfold L0; fun_prop

theorem elem : RTS.Elem (rho (L0 : E → ℝ)) Sampler.flip (fun (s : Sub) (b : Unit) => act (fun _ : Unit => fld (scr (L0 : E → ℝ))) (s, b))
    (fun s b z => energy L0 (fun _ : Unit => fld (scr (L0 : E → ℝ))) [(s, b)] z) :=
  ray_elem (g := fun _ : Unit => fld (scr (L0 : E → ℝ))) (cont_fld.measurable.comp measurable_fst) meas_L0

theorem st_runW (T : List Sub) (z : Phase E) : st (fld (scr (L0 : E → ℝ))) T z =
    RTS.runW (fun (s : Sub) (b : Unit) => act (fun _ : Unit => fld (scr (L0 : E → ℝ))) (s, b)) (T.map fun m => (m, ())) z :=
  (ray_run _ _).symm

theorem en_totW (T : List Sub) (z : Phase E) : en (L0 : E → ℝ) T z =
    RTS.totW (fun (s : Sub) (b : Unit) => act (fun _ : Unit => fld (scr (L0 : E → ℝ))) (s, b))
      (fun s b z => energy L0 (fun _ : Unit => fld (scr (L0 : E → ℝ))) [(s, b)] z) (T.map fun m => (m, ())) z :=
  (ray_tot _ _).symm

theorem meas_st (h : ℝ) : Measurable fun p : Phase E × (Fin K → J) => st (fld (scr (L0 : E → ℝ))) ((steps l p.2).map (scale h)) p.1 :=
  measurable_from_prod_countable_left fun ω => (cont_word (steps l ω) continuous_const continuous_id).1.measurable

theorem meas_enW (h : ℝ) : Measurable fun p : Phase E × (Fin K → J) => en (L0 : E → ℝ) ((steps l p.2).map (scale h)) p.1 :=
  measurable_from_prod_countable_left fun ω => (cont_en (steps l ω) continuous_const continuous_id).measurable

/-- **The conditions of `thm:exactness`** for a random choice of the schemes. -/
theorem paired (hl : ∀ j, Comp (l j)) (h : ℝ) {Ξ : Measure (Fin K → J)} (hΞ : MeasurePreserving (fun ω : Fin K → J => ω ∘ Fin.rev) Ξ Ξ) :
    Paired (rho (L0 : E → ℝ)) Ξ (fun ω => st (fld (scr (L0 : E → ℝ))) ((steps l ω).map (scale h))) Sampler.flip (fun ω => ω ∘ Fin.rev)
      (fun ω => en (L0 : E → ℝ) ((steps l ω).map (scale h))) where
  measΨ := meas_st h
  measW := meas_enW h
  flip := Sampler.flip_flip
  flipρ := flip_rho
  ι_invol ω := by funext i; simp
  ιΞ := hΞ
  pair ω z := by
    rw [steps_rev hl, st_runW, st_runW, List.map_reverse]; exact RTS.runW_reverse elem _ z
  odd ω z := by
    rw [steps_rev hl, en_totW, en_totW, st_runW, List.map_reverse]; exact RTS.totW_reverse elem _ z
  cov ω f hf := by
    simp only [st_runW, en_totW]; exact RTS.lintegral_word elem _ hf

end pairing

/-! ### The chain of the positions -/

section chain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] (l : J → List Sub) (K : ℕ)

/-- The acceptance probability from `x` with the velocity `u` and the choices `ω`. -/
noncomputable def ac (h : ℝ) (p : E × (Dir E × (Fin K → J))) : ℝ≥0∞ := ShelLim.acc ((steps l p.2.2).map (scale h)) (p.1, p.2.1)

/-- The end of the trajectory. -/
noncomputable def fin (h : ℝ) (p : E × (Dir E × (Fin K → J))) : E :=
  (st (fld (scr (L0 : E → ℝ))) ((steps l p.2.2).map (scale h)) (p.1, p.2.1)).1

theorem meas_ac (h : ℝ) : Measurable (ac (E := E) l K h) := by
  have c : Measurable fun p : E × (Dir E × (Fin K → J)) => (((p.1, p.2.1), p.2.2) : Phase E × (Fin K → J)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have m := (meas_enW (E := E) (l := l) (K := K) h).comp c
  simp only [Function.comp_def] at m
  have e : ac (E := E) l K h = fun p => ENNReal.ofReal (min 1 (exp (-en (L0 : E → ℝ) ((steps l p.2.2).map (scale h)) (p.1, p.2.1)))) := rfl
  rw [e]
  exact (measurable_const.min m.neg.exp).ennreal_ofReal

theorem meas_fin (h : ℝ) : Measurable (fin (E := E) l K h) :=
  measurable_fst.comp ((meas_st (E := E) (l := l) (K := K) h).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

variable (Ξ : Measure (Fin K → J)) [IsProbabilityMeasure Ξ]

/-- The acceptance rate from `x`. -/
noncomputable def rate (h : ℝ) (x : E) : ℝ≥0∞ := ∫⁻ q, ac l K h (x, q) ∂(unif E).prod Ξ

/-- One iteration of the adjusted ray tracer with a full refresh, seen in the position. -/
noncomputable def pos (h : ℝ) : Kernel E E :=
  ExactChain.draw ((unif E).prod Ξ) (ac l K h) (fin l K h) Prod.fst (meas_ac l K h) (meas_fin l K h) measurable_fst

theorem ac_le (h : ℝ) (p : E × (Dir E × (Fin K → J))) : ac l K h p ≤ 1 := ShelLim.acc_le _ _

theorem rate_le (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (x : E) : rate l K Ξ h x ≤ 1 := by
  haveI := FarRate.nontriv hD
  calc rate l K Ξ h x ≤ ∫⁻ _, 1 ∂(unif E).prod Ξ := lintegral_mono fun q => ac_le l K h _
    _ = 1 := by simp

theorem markov (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) : IsMarkovKernel (pos (E := E) l K Ξ h) := by
  haveI := FarRate.nontriv hD
  exact ExactChain.markov_draw _ _ _ (ac_le l K h)

/-- `pos` is the position part of a full refresh followed by the adjusted chain of `thm:exactness`. -/
theorem position (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Comp (l j)) (h : ℝ)
    (hΞ : MeasurePreserving (fun ω : Fin K → J => ω ∘ Fin.rev) Ξ Ξ) (z : Phase E) :
    ((ExactChain.adjusted (paired (E := E) hl h hΞ) ∘ₖ LargeRadialChain.refr (unif E)) z).map Prod.fst = pos l K Ξ h z.1 := by
  haveI := FarRate.nontriv hD
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun p : E × Dir E => g p.1 := hg.comp measurable_fst
  have mA : Measurable fun q : Phase E => ∫⁻ z', g z'.1 ∂ExactChain.adjusted (paired (E := E) hl h hΞ) q := hg1.lintegral_kernel
  have mI : Measurable fun q : Dir E × (Fin K → J) => ac l K h (z.1, q) * g (fin l K h (z.1, q)) + (1 - ac l K h (z.1, q)) * g z.1 := by
    have a : Measurable fun q : Dir E × (Fin K → J) => ac l K h (z.1, q) := (meas_ac l K h).comp measurable_prodMk_left
    have b : Measurable fun q : Dir E × (Fin K → J) => g (fin l K h (z.1, q)) := hg.comp ((meas_fin l K h).comp measurable_prodMk_left)
    exact (a.mul b).add ((measurable_const.sub a).mul measurable_const)
  rw [lintegral_map hg measurable_fst, Kernel.lintegral_comp _ _ _ hg1, LargeRadialChain.lintegral_refr mA, pos,
    ExactChain.lintegral_draw _ _ _ hg, lintegral_prod _ mI.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [ExactChain.adjusted, ExactChain.lintegral_draw _ _ _ hg1]
  refine lintegral_congr fun ω => ?_
  have e : RTS.acc (fun p : Phase E × (Fin K → J) => en (L0 : E → ℝ) ((steps l p.2).map (scale h)) p.1) ((z.1, u), ω) =
      ac l K h (z.1, (u, ω)) := by
    rw [ac, ShelLim.acc, RTS.acc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  rw [e]; rfl

/-- A rejected trajectory leaves the position where it is. -/
theorem stay (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (x : E) : 1 - rate l K Ξ h x ≤ pos l K Ξ h x {x} := by
  haveI := FarRate.nontriv hD
  have ma : Measurable fun q : Dir E × (Fin K → J) => ac l K h (x, q) := (meas_ac l K h).comp measurable_prodMk_left
  have fi : ∫⁻ q, ac l K h (x, q) ∂(unif E).prod Ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le l K Ξ hD h x)
  have e : 1 - rate l K Ξ h x = ∫⁻ q, (1 - ac l K h (x, q)) ∂(unif E).prod Ξ := by
    rw [lintegral_sub ma fi (.of_forall fun q => ac_le l K h _), lintegral_one, measure_univ]; rfl
  rw [e, ← lintegral_indicator_one (measurableSet_singleton x), pos,
    ExactChain.lintegral_draw _ _ _ (measurable_one.indicator (measurableSet_singleton x))]
  refine lintegral_mono fun q => ?_
  simp only [indicator_of_mem (mem_singleton x), Pi.one_apply, mul_one]
  exact le_add_self

theorem stay_pow (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (x : E) (n : ℕ) :
    (1 - rate l K Ξ h x) ^ n ≤ (pos l K Ξ h ^ n) x {x} := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : ℝ≥0∞) ≤ (Kernel.id : Kernel E E) x {x}
    rw [Kernel.id_apply, dirac_apply' _ (measurableSet_singleton x)]; simp
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton x), pow_succ, mul_comm]
    calc (1 - rate l K Ξ h x) * (1 - rate l K Ξ h x) ^ n ≤ pos l K Ξ h x {x} * (pos l K Ξ h ^ n) x {x} := by
          gcongr; exact stay l K Ξ hD h x
      _ = ∫⁻ y in {x}, pos l K Ξ h y {x} ∂(pos l K Ξ h ^ n) x :=
          (lintegral_singleton (μ := (pos l K Ξ h ^ n) x) (fun y => pos l K Ξ h y {x}) x).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The first iteration from the mode ends at distance `K h` with probability one. -/
theorem first (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Comp (l j)) {h : ℝ} (h0 : 0 ≤ h) : pos l K Ξ h (0 : E) {x | ‖x‖ = K * h} = 1 := by
  haveI := FarRate.nontriv hD
  have mS : MeasurableSet {x : E | ‖x‖ = K * h} := measurableSet_eq_fun measurable_norm measurable_const
  rw [← lintegral_indicator_one mS, pos, ExactChain.lintegral_draw _ _ _ (measurable_one.indicator mS)]
  have pt : ∀ q : Dir E × (Fin K → J), ac l K h ((0 : E), q) * {x : E | ‖x‖ = K * h}.indicator 1 (fin l K h ((0 : E), q)) +
      (1 - ac l K h ((0 : E), q)) * {x : E | ‖x‖ = K * h}.indicator 1 ((0 : E), q).1 = 1 := fun q => by
    obtain ⟨a, b⟩ := ShelMode.from_mode (FarRate.cod_pos hD) hl q.2 h q.1
    have a1 : ac l K h ((0 : E), q) = 1 := by rw [ac, ShelLim.acc, a]; simp
    have b1 : fin l K h ((0 : E), q) ∈ {x : E | ‖x‖ = K * h} := by
      rw [mem_setOf_eq, fin, b, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [a1, indicator_of_mem b1]; simp
  simp only [pt]
  simp

end chain

/-! ### The acceptance rate -/

/-- If `W/h²` is close to `κ ≠ 0` with high probability, the mean of `min 1 (exp (-W))` is close to `min 1 (exp (-h² κ))`. -/
theorem rate_close {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {W : Ω → ℝ} (mW : Measurable W) {κ ε ε' h : ℝ}
    (hκ : κ ≠ 0) (ε0 : 0 < ε) (h0 : 0 < h) (h1 : ε' ≤ ε / 2) (h2 : ε' ≤ |κ| / 2) (h3 : ε' ≤ |κ| * (ε / 2) / 2)
    (a : ν {u | ε' ≤ |W u / h ^ 2 - κ|} ≤ ENNReal.ofReal ε') :
    |(∫⁻ u, ENNReal.ofReal (min 1 (exp (-W u))) ∂ν).toReal - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε := by
  obtain ⟨B, hB⟩ : ∃ B : Set Ω, B = {u | ε' ≤ |W u / h ^ 2 - κ|} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    rw [hB]; exact measurableSet_le measurable_const ((mW.div_const _).sub_const _).abs
  rw [← hB] at a
  have a' : ν.real B ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (a.trans (ENNReal.ofReal_le_ofReal h1))
  have f1 : ∀ s : ℝ, 0 ≤ min 1 (exp (-s)) ∧ min 1 (exp (-s)) ≤ 1 := fun s => ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
  have mf : Measurable fun u => min 1 (exp (-W u)) := measurable_const.min mW.neg.exp
  have int : Integrable (fun u => min 1 (exp (-W u))) ν :=
    Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun u => by rw [Real.norm_of_nonneg (f1 _).1]; exact (f1 _).2)
  have iB : Integrable (fun u => B.indicator (1 : Ω → ℝ) u) ν := (integrable_const (1 : ℝ)).indicator mB
  have pt : ∀ u, |min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε / 2 + B.indicator 1 u := fun u => by
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu, Pi.one_apply]
      have p1 := f1 (W u)
      have p2 := f1 (h ^ 2 * κ)
      rw [abs_le]; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
    · rw [indicator_of_notMem hu, add_zero]
      rw [hB, mem_setOf_eq, not_le] at hu
      have e : W u = h ^ 2 * (W u / h ^ 2) := by field_simp
      rw [e]
      exact ShelJoint.close hκ (half_pos ε0) (hu.trans_le h2) (hu.trans_le h3) h
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => (f1 (W u)).1) mf.aestronglyMeasurable]
  calc |∫ u, min 1 (exp (-W u)) ∂ν - min 1 (exp (-(h ^ 2 * κ)))|
      = |∫ u, (min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))) ∂ν| := by
        rw [integral_sub int (integrable_const _)]; simp
    _ ≤ ∫ u, |min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ u, (ε / 2 + B.indicator 1 u) ∂ν := integral_mono (int.sub (integrable_const _)).abs ((integrable_const _).add iB) pt
    _ = ε / 2 + ν.real B := by
      rw [integral_add (integrable_const _) iB, integral_indicator_one mB]; simp
    _ ≤ ε := by linarith

section rates

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
  {l : J → List Sub}

/-- **The acceptance rate for independent choices.** -/
theorem formula (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : bbar P l * (r ^ 2 - ShelFlow.mt r θ) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          |(rate l K (Measure.pi fun _ : Fin K => P) h x).toReal - min 1 (exp (-(h ^ 2 * (bbar P l * (r ^ 2 - ShelFlow.mt r θ)))))| ≤ ε := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  rw [← hk] at hκ
  have κ0 : 0 < |κ| := abs_pos.mpr hκ
  obtain ⟨d, d0, D₀, hD₀, H⟩ := rand P hl r θ0 (show 0 < min (ε / 2) (min (|κ| / 2) (|κ| * (ε / 2) / 2)) by positivity)
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  haveI := FarRate.nontriv (hD₀.trans hD)
  have a := H E hD K x h h0 h1 hx hK
  rw [← hk] at a ⊢
  have c : Measurable fun q : Dir E × (Fin K → J) => (((x, q.1), q.2) : Phase E × (Fin K → J)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have mW := (meas_enW (E := E) (l := l) (K := K) h).comp c
  simp only [Function.comp_def] at mW
  have e : rate l K (Measure.pi fun _ : Fin K => P) h x = ∫⁻ q, ENNReal.ofReal (min 1 (exp (-en (L0 : E → ℝ) ((steps l q.2).map (scale h)) (x, q.1))))
      ∂(unif E).prod (Measure.pi fun _ : Fin K => P) := rfl
  rw [e]
  refine rate_close (ν := (unif E).prod (Measure.pi fun _ : Fin K => P)) mW hκ ε0 h0 (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) ?_
  refine le_trans (le_of_eq ?_) a
  have ms : Measurable (Prod.swap : (Fin K → J) × Dir E → Dir E × (Fin K → J)) := measurable_swap
  rw [← Measure.prod_swap, Measure.map_apply ms]
  · rfl
  · exact measurableSet_le measurable_const ((mW.div_const _).sub_const _).abs

/-- **Rejection.** -/
theorem low (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : 0 < bbar P l * (r ^ 2 - ShelFlow.mt r θ)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          rate l K (Measure.pi fun _ : Fin K => P) h x ≤ ENNReal.ofReal ε := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula P hl θ0 hκ.ne' (half_pos ε0)
  rw [← hk] at hκ H
  refine ⟨d, d0, max 1 (-log (ε / 2) / κ), by positivity, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  have hp : 1 ≤ h := (le_max_left _ _).trans h0
  have a := (abs_le.mp (H E hD K x h (by linarith) h1 hx hK)).2
  have b : exp (-(h ^ 2 * κ)) ≤ ε / 2 := by
    have c := (le_max_right 1 (-log (ε / 2) / κ)).trans h0
    rw [div_le_iff₀ hκ] at c
    calc exp (-(h ^ 2 * κ)) ≤ exp (log (ε / 2)) := exp_le_exp.mpr (by nlinarith [mul_pos hκ hκ, mul_nonneg hκ.le (by nlinarith : 0 ≤ h ^ 2 - h)])
      _ = ε / 2 := exp_log (by positivity)
  have c : (rate l K (Measure.pi fun _ : Fin K => P) h x).toReal ≤ ε := by
    have := min_le_right 1 (exp (-(h ^ 2 * κ)))
    linarith
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le l K _ (hD₀.trans hD) h x))]
  exact ENNReal.ofReal_le_ofReal c

/-- **Acceptance.** -/
theorem high (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : bbar P l * (r ^ 2 - ShelFlow.mt r θ) < 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ rate l K (Measure.pi fun _ : Fin K => P) h x := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula P hl θ0 hκ.ne ε0
  rw [← hk] at hκ H
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  have a := (abs_le.mp (H E hD K x h h0 h1 hx hK)).1
  rw [min_eq_left (one_le_exp (by nlinarith [sq_nonneg h]))] at a
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ε0.le,
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (rate_le l K _ (hD₀.trans hD) h x))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The chain from the mode.** Let `β̄ > 0` and `θ > 1`, or `β̄ < 0` and `θ < 1`. If `h` is large, `h/√D` small, `K h/√D` close to `θ`
and `D` large, then the first iteration from the mode ends at distance `K h`, and from every point at this distance the chain
stays where it is for `n` iterations with probability at least `1 - ε`. -/
theorem stuck (hl : ∀ j, Comp (l j)) {θ : ℝ} (θ0 : 0 < θ) (hs : 0 < bbar P l ∧ 1 < θ ∨ bbar P l < 0 ∧ θ < 1) (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          pos l K (Measure.pi fun _ : Fin K => P) h (0 : E) {x | ‖x‖ = K * h} = 1 ∧
            ∀ x : E, ‖x‖ = K * h → 1 - ENNReal.ofReal ε ≤ (pos l K (Measure.pi fun _ : Fin K => P) h ^ n) x {x} := by
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ n * δ ≤ min ε 1 := ⟨min ε 1 / (n + 1), by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [lt_min ε0 one_pos]⟩
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := low P hl θ0 (ShelMode.sign_mode θ0 hs) δ0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K h h0 h1 hK
  have hD2 := hD₀.trans hD
  refine ⟨first l K _ hD2 hl (H0.le.trans h0), fun x hx => ?_⟩
  have a := H E hD K x h h0 h1 (by rw [hx]; exact hK) hK
  refine le_trans ?_ (stay_pow l K _ hD2 h x n)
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

/-- After `n + 1` iterations the chain from the mode is still at distance `K h` with probability at least `1 - ε`. -/
theorem stuck_law (hl : ∀ j, Comp (l j)) {θ : ℝ} (θ0 : 0 < θ) (hs : 0 < bbar P l ∧ 1 < θ ∨ bbar P l < 0 ∧ θ < 1) (n : ℕ) {ε : ℝ}
    (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos l K (Measure.pi fun _ : Fin K => P) h ^ (n + 1)) (0 : E) {x | ‖x‖ = K * h} := by
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := stuck P hl θ0 hs n ε0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K h h0 h1 hK
  obtain ⟨a, b⟩ := H E hD K h h0 h1 hK
  have mS : MeasurableSet {x : E | ‖x‖ = K * h} := measurableSet_eq_fun measurable_norm measurable_const
  haveI := markov (E := E) l K (Measure.pi fun _ : Fin K => P) (hD₀.trans hD) h
  rw [add_comm n 1, Kernel.pow_add_apply_eq_lintegral _ 1 n (0 : E) mS, pow_one]
  calc 1 - ENNReal.ofReal ε = ∫⁻ x in {x : E | ‖x‖ = K * h}, (1 - ENNReal.ofReal ε) ∂pos l K (Measure.pi fun _ : Fin K => P) h (0 : E) := by
        rw [setLIntegral_const, a, mul_one]
    _ ≤ ∫⁻ x in {x : E | ‖x‖ = K * h}, (pos l K (Measure.pi fun _ : Fin K => P) h ^ n) x {x | ‖x‖ = K * h}
        ∂pos l K (Measure.pi fun _ : Fin K => P) h (0 : E) := by
        refine setLIntegral_mono' mS fun x hx => (b x hx).trans (measure_mono ?_)
        intro y hy; rw [mem_singleton_iff.mp hy]; exact hx
    _ ≤ _ := setLIntegral_le_lintegral _ _

end rates

end RTS.ShelChain
