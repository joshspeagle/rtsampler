import RTS.Adjusted.OffShell.AdjustedChainFromMode

/-!
# The adjusted chain with a random choice of the scheme (paper: `prop:off-shell`(iii), (v))

A trajectory draws the compositions `ω` of its `K` steps from a law `Ξ`, independently of the state.

* `paired`: the trajectories satisfy the conditions of `thm:exactness` for every `Ξ` that is invariant under reversal, for example
  independent choices.
* `pos`: one iteration of the adjusted ray tracer with a full refresh, seen in the position. `position`: it is the position part of
  a full refresh followed by the adjusted chain of `thm:exactness`.
* `formula`, `low`, `high`: the acceptance rate for independent choices is `min 1 (exp (-h² κ)) + o(1)` with
  `κ = β̄ (r² - m(θ)) ≠ 0`.
* `first`, `stuck`: the chain from the mode. If `β̄ > 0` and `θ > 1` or `β̄ < 0` and `θ < 1`, it accepts the first trajectory and then
  stays for any fixed number of iterations with probability close to one.
* `pos_fixed`: the chain `ShelMode.pos` for a fixed list is the case of a law that gives probability one to this list.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelChain

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelJoint
open GaussianStart (L0)

/-! ### Pairing -/

section pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] {l : J → List Sub} {K : ℕ}

omit [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem steps_rev (hl : ∀ j, (l j).reverse = l j) (h : ℝ) (ω : Fin K → J) :
    (steps l (ω ∘ Fin.rev)).map (scale h) = ((steps l ω).map (scale h)).reverse := by
  have e : List.ofFn (ω ∘ Fin.rev) = (List.ofFn ω).reverse := by
    apply List.ext_getElem <;> simp [Fin.rev]
    intro i h1
    congr 2; omega
  have e2 : List.reverse ∘ l = l := funext hl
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
theorem paired (hl : ∀ j, (l j).reverse = l j) (h : ℝ) {Ξ : Measure (Fin K → J)} (hΞ : MeasurePreserving (fun ω : Fin K → J => ω ∘ Fin.rev) Ξ Ξ) :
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
theorem position [Nontrivial E] (hl : ∀ j, (l j).reverse = l j) (h : ℝ)
    (hΞ : MeasurePreserving (fun ω : Fin K → J => ω ∘ Fin.rev) Ξ Ξ) (z : Phase E) :
    ((ExactChain.adjusted (paired (E := E) hl h hΞ) ∘ₖ LargeRadialChain.refr (unif E)) z).map Prod.fst = pos l K Ξ h z.1 := by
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

theorem stay_pow (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (x : E) (n : ℕ) : (1 - rate l K Ξ h x) ^ n ≤ (pos l K Ξ h ^ n) x {x} := by
  have := FarRate.nontriv hD
  exact ShelMode.draw_stay (meas_ac l K h) (meas_fin l K h) (ac_le l K h) x n

/-- The first iteration from the mode ends at distance `K h` with probability one. -/
theorem first (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Comp (l j)) {h : ℝ} (h0 : 0 ≤ h) : pos l K Ξ h (0 : E) {x | ‖x‖ = K * h} = 1 := by
  have := FarRate.nontriv hD
  exact ShelMode.draw_accept (meas_ac l K h) (meas_fin l K h) (measurableSet_eq_fun measurable_norm measurable_const) 0
    fun q => ShelMode.accept_mode (FarRate.cod_pos hD) hl q.2 h0 q.1

/-- The chain `ShelMode.pos` for one list is `pos` for the law that gives probability one to this list. So `position` identifies it with the position
part of a full refresh followed by the adjusted chain of `thm:exactness` if the list is a palindrome. -/
theorem pos_fixed [Nontrivial E] (ω : Fin K → J) (h : ℝ) :
    ShelMode.pos (E := E) (steps l ω) h = pos l K (dirac ω) h ∧ ∀ x : E, ShelLim.rate ((steps l ω).map (scale h)) x = rate l K (dirac ω) h x := by
  have key : ∀ f : Dir E × (Fin K → J) → ℝ≥0∞, Measurable f → ∫⁻ q, f q ∂(unif E).prod (dirac ω) = ∫⁻ u, f (u, ω) ∂unif E := fun f mf => by
    rw [Measure.prod_dirac, lintegral_map mf measurable_prodMk_right]
  have a : ∀ x : E, Measurable fun q : Dir E × (Fin K → J) => ac l K h (x, q) := fun x => (meas_ac l K h).comp measurable_prodMk_left
  refine ⟨?_, fun x => (key _ (a x)).symm⟩
  ext1 x
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [ShelMode.pos, pos, ExactChain.lintegral_draw _ _ _ hg, ExactChain.lintegral_draw _ _ _ hg, key]
  · rfl
  · exact ((a x).mul (hg.comp ((meas_fin l K h).comp measurable_prodMk_left))).add ((measurable_const.sub (a x)).mul (measurable_const (a := g x)))

end chain

/-! ### The acceptance rate -/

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
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula P hl θ0 hκ.ne' (half_pos ε0)
  exact ⟨d, d0, _, zero_lt_one.trans_le (le_max_left _ _), D₀, hD₀, fun E _ _ _ _ _ hD K x h h0 h1 hx hK =>
    reject_of hκ ε0 h0 (rate_le l K _ (hD₀.trans hD) h x) (H E hD K x h (zero_lt_one.trans_le ((le_max_left _ _).trans h0)) h1 hx hK)⟩

/-- **Acceptance.** -/
theorem high (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : bbar P l * (r ^ 2 - ShelFlow.mt r θ) < 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ rate l K (Measure.pi fun _ : Fin K => P) h x := by
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula P hl θ0 hκ.ne ε0
  exact ⟨d, d0, D₀, hD₀, fun E _ _ _ _ _ hD K x h h0 h1 hx hK => accept_of hκ ε0 (rate_le l K _ (hD₀.trans hD) h x) (H E hD K x h h0 h1 hx hK)⟩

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
  obtain ⟨δ, δ0, hδ⟩ := ShelMode.pow_close n ε0
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := low P hl θ0 (ShelMode.sign_mode θ0 hs) δ0
  exact ⟨d, d0, H₀, H0, D₀, hD₀, fun E _ _ _ _ _ hD K h h0 h1 hK => ⟨first l K _ (hD₀.trans hD) hl (H0.le.trans h0), fun x hx =>
    (hδ _ (H E hD K x h h0 h1 (by rw [hx]; exact hK) hK)).trans (stay_pow l K _ (hD₀.trans hD) h x n)⟩⟩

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
  exact ShelMode.stay_in mS a b

end rates

end RTS.ShelChain
