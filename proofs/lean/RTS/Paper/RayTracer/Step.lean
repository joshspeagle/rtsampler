import RTS.Paper.RayTracer.Algorithm
import RTS.Dynamics.Flow.FlowInvariance

/-!
# One-step reversibility and volume Jacobian (`prop:step`, Proposition 1)

The paper (writing `z_h` for the turn normalizer, called `Z` in the Lean definitions below):

> The isokinetic equations of motion are `ẋ = v`, `v̇ = (D/(D - 1)) (I - v vᵀ/D) s(x)`. (1)
>
> **Proposition 1 (One-step reversibility and volume Jacobian).** Let `log π` be twice continuously differentiable, and let `ŝ` be the
> score or any measurable function of position.
>
> (i) The continuous flow (1) exists for all times and leaves invariant the joint distribution `ρ` under which `x ~ π` and `v/√D` is
> uniform on the unit sphere and independent of `x`.
>
> (ii) The discrete step (4) is time-reversible under momentum flip: if it maps `(x, v)` to `(x', v')`, then it maps `(x', -v')` to
> `(x, -v)`.
>
> (iii) The step (4) scales phase-space volume near `(x, v)` by the Jacobian determinant `z_h^{-(D-1)}`, where `z_h` is given by (5) with
> `g = ŝ(y)`.

**Where to look.** `Motion` is the equation (1), `volumeOfStates` is the volume in the part (iii), and `one_step` is the proposition. The step
`step` and the number `Z` are defined in `RTS/Paper/RayTracer/Algorithm.lean`.

**Notation.** `E` is `ℝ^D` and `dim E` is `D`. The target is `π ∝ e^{-L}` with the score `score L = -∇L`, and `equilibrium L` is the joint
distribution `ρ` of `(x, v)` in the part (i). The set `step h s '' A` is the image of the set `A` under the step.

**Differences from the paper.**
* The part (i) says more than the paper: the motion with a given start is unique.
* The part (i) does not assume that `e^{-L}` has a finite integral. If the integral is infinite, `target L` is zero and the claim about the
  distribution is empty.
* The part (iii) says for sets what the paper says for small volumes: the image of a set `A` of states has the volume `∫_A Z^{-(D-1)}`. The
  volume is the product of the Lebesgue measure for the position and of the uniform distribution on the sphere `|v| = √D` for the velocity.

**The conditions can hold**, for example for the standard normal target (`one_step_example`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The motion (1)**: `x` and `v` are functions of the time `t` with `ẋ = v` and `v̇ = (D/(D - 1)) (s(x) - (v · s(x)/D) v)` at all
times. -/
def Motion (s : E → E) (x v : ℝ → E) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v ((dim E / (dim E - 1)) • (s (x t) - (⟪v t, s (x t)⟫ / dim E) • v t)) t

/-- **The volume of a set of states**: the Lebesgue measure for the position times the uniform distribution on the sphere of radius `√D`
for the velocity. -/
noncomputable def volumeOfStates (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure (State E) := volume.prod (uniformVelocity E)

end Definitions

/-! ### The motion in the units of the archive -/

section Bridge

set_option linter.unusedSectionVars false

open Sampler (Phase KK DKD Sub cod)
open FlowMap (IsRay flow tang)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The field of the archive for the score `s`. -/
noncomputable def fieldU (s : E → E) (x : E) : E := (cod E : ℝ)⁻¹ • s x

/-- A solution in the units of the archive gives a motion of the paper. The time of the archive is `√D t`. -/
theorem motion_of_ray (hD : 2 ≤ Module.finrank ℝ E) {s : E → E} {γ : ℝ → Phase E} (hγ : IsRay (fieldU s) γ) :
    Motion s (fun t => (ofUnit (γ (√(dim E) * t))).1) fun t => (ofUnit (γ (√(dim E) * t))).2 := by
  intro t
  have r0 := root_pos hD
  have q : √(dim E) * √(dim E) = dim E := mul_self_sqrt (dim_pos hD).le
  have d1 : dim E - 1 ≠ 0 := by linarith [one_lt_dim hD]
  have c : HasDerivAt (fun t : ℝ => √(dim E) * t) (√(dim E)) t := by simpa using (hasDerivAt_id t).const_mul √(dim E)
  obtain ⟨a, b⟩ := hγ (√(dim E) * t)
  refine ⟨?_, ?_⟩
  · have := a.scomp t c
    exact this
  · have := (b.scomp t c).const_smul √(dim E)
    refine this.congr_deriv ?_
    simp only [ofUnit, fieldU, tang, cod_eq hD, inner_smul_left, inner_smul_right, RCLike.conj_to_real, smul_sub, smul_smul]
    rw [← mul_assoc, ← mul_assoc, q]
    congr 1
    congr 1
    have e : √(dim E) * ⟪((γ (√(dim E) * t)).2 : E), s (γ (√(dim E) * t)).1⟫ / dim E * √(dim E) =
        ⟪((γ (√(dim E) * t)).2 : E), s (γ (√(dim E) * t)).1⟫ := by
      have := (dim_pos hD).ne'
      rw [div_mul_eq_mul_div, mul_right_comm, q]; field_simp
    rw [e]; ring

/-- The speed stays constant. -/
theorem Motion.speed (hD : 2 ≤ Module.finrank ℝ E) {s : E → E} (hs : Continuous s) {x v : ℝ → E} (m : Motion s x v)
    (h0 : ‖v 0‖ = √(dim E)) (t : ℝ) : ‖v t‖ = √(dim E) := by
  have p0 := dim_pos hD
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (m t).1.continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (m t).2.continuousAt
  let b : ℝ → ℝ := fun t => -(2 * (dim E / (dim E - 1)) / dim E) * ⟪v t, s (x t)⟫
  have cb : Continuous b := by fun_prop
  have T0 : 0 < |t| + 1 := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn cb.continuousOn
  have key := FlowMap.zero_of_linear (w := fun t => ‖v t‖ ^ 2 - dim E) (b := b) (T := |t| + 1) (C := C) T0
    (fun r hr => hC r ⟨hr.1.le, hr.2.le⟩) (fun r _ => by
      have := ((m r).2.norm_sq).sub_const (dim E)
      refine this.congr_deriv ?_
      simp only [b, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      field_simp
      ring) (by rw [h0, sq_sqrt p0.le, sub_self]) t (abs_lt.mp (by linarith))
  have e : ‖v t‖ ^ 2 = dim E := by linarith [key]
  rw [← e, sqrt_sq (norm_nonneg _)]

/-- A motion of the paper gives a solution in the units of the archive. -/
theorem ray_of_motion (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {s : E → E} (hs : Continuous s) {x v : ℝ → E} (m : Motion s x v)
    (h0 : ‖v 0‖ = √(dim E)) : IsRay (fieldU s) fun t => toUnit e (x (t / √(dim E)), v (t / √(dim E))) := by
  intro t
  have r0 := root_pos hD
  have q : √(dim E) * √(dim E) = dim E := mul_self_sqrt (dim_pos hD).le
  have d1 : dim E - 1 ≠ 0 := by linarith [one_lt_dim hD]
  have c : HasDerivAt (fun t : ℝ => t / √(dim E)) (√(dim E))⁻¹ t := by simpa using (hasDerivAt_id t).div_const √(dim E)
  have w : ∀ r, ((toUnit e (x (r / √(dim E)), v (r / √(dim E)))).2 : E) = (√(dim E))⁻¹ • v (r / √(dim E)) := fun r => by
    have sp := m.speed hD hs h0 (r / √(dim E))
    have n0 : v (r / √(dim E)) ≠ 0 := norm_ne_zero_iff.mp (by rw [sp]; exact r0.ne')
    change (ProductStart.dir e (v (r / √(dim E))) : E) = _
    rw [ProductStart.dir_of e n0, sp]
  obtain ⟨a, b⟩ := m (t / √(dim E))
  refine ⟨?_, ?_⟩
  · rw [w]; exact a.scomp t c
  · simp only [w]
    refine ((b.scomp t c).const_smul (√(dim E))⁻¹).congr_deriv ?_
    simp only [toUnit, fieldU, tang, cod_eq hD, inner_smul_left, inner_smul_right, RCLike.conj_to_real, smul_sub, smul_smul]
    have q' : (√(dim E))⁻¹ * (√(dim E))⁻¹ = (dim E)⁻¹ := by rw [← mul_inv, q]
    have p0 := (dim_pos hD).ne'
    congr 1
    · congr 1; rw [← mul_assoc, q']; field_simp
    · congr 1
      field_simp

variable [MeasurableSpace E] [BorelSpace E]

theorem volumeOfStates_eq : volumeOfStates E = ((volume : Measure E).prod (Sampler.unif E)).map ofUnit :=
  prod_ofUnit volume (Sampler.unif E)

/-- One step of the archive with a fixed score. -/
noncomputable def stepU (h : ℝ) (s : E → E) (z : Phase E) : Phase E :=
  Sampler.run (fun (_ : Unit) y => (dim E - 1)⁻¹ • s y) ((DKD (h * √(dim E))).map fun m => (m, ())) z

theorem step_ofUnit (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) (z : Phase E) :
    step h s (ofUnit z) = ofUnit (stepU h s z) := step_eq hD h0 s z _ () fun _ => rfl

/-- The step undoes itself after a change of the sign of the velocity. -/
theorem step_reverse (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) {z : State E} (hz : ‖z.2‖ = √(dim E)) :
    step h s ((step h s z).1, -(step h s z).2) = (z.1, -z.2) := by
  obtain ⟨w, rfl⟩ := range_ofUnit hD hz
  have fl : ∀ w : Phase E, ((ofUnit w).1, -(ofUnit w).2) = ofUnit (Sampler.flip w) := fun w => by simp [ofUnit, Sampler.flip]
  rw [step_ofUnit hD h0, fl, step_ofUnit hD h0, fl]
  congr 1
  have := Sampler.run_reverse (fun (_ : Unit) y => (dim E - 1)⁻¹ • s y) ((DKD (h * √(dim E))).map fun m => (m, ())) w
  exact this

theorem step_speed (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) {z : State E} (hz : ‖z.2‖ = √(dim E)) :
    ‖(step h s z).2‖ = √(dim E) := by
  obtain ⟨w, rfl⟩ := range_ofUnit hD hz
  rw [step_ofUnit hD h0, speed_ofUnit]

theorem step_meas' (h : ℝ) {s : E → E} (hs : Measurable s) : Measurable fun z : State E => step h s z :=
  (step_meas h (B := Unit) (s := fun _ => s) (hs.comp measurable_snd)).comp (measurable_id.prodMk (measurable_const (a := ())))

/-- The change of the volume in the units of the archive. -/
theorem step_volume (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {s : E → E} (hs : Measurable s) {f : State E → ENNReal}
    (hf : Measurable f) :
    ∫⁻ z, f (step h s z) * ENNReal.ofReal (Z h z.2 (s (mid h z)) ^ (-(dim E - 1))) ∂volumeOfStates E = ∫⁻ z, f z ∂volumeOfStates E := by
  have ms := step_meas' h hs
  have mZ : Measurable fun z : State E => Z h z.2 (s (mid h z)) := by
    have := (Z_meas (E := E) h).comp (measurable_snd.prodMk (hs.comp (mid_meas h)))
    exact this
  have mg : Measurable fun p : E × Unit => (dim E - 1)⁻¹ • s p.1 := (hs.comp measurable_fst).const_smul _
  have mW : Measurable fun z : State E => f (step h s z) * ENNReal.ofReal (Z h z.2 (s (mid h z)) ^ (-(dim E - 1))) :=
    (hf.comp ms).mul (mZ.pow_const _).ennreal_ofReal
  rw [volumeOfStates_eq, lintegral_map hf ofUnit_meas, lintegral_map mW ofUnit_meas]
  refine Eq.trans ?_ (Sampler.lintegral_run (g := fun (_ : Unit) y => (dim E - 1)⁻¹ • s y) mg
    ((DKD (h * √(dim E))).map fun m => (m, ())) (hf.comp ofUnit_meas))
  refine lintegral_congr fun z => ?_
  have m : mid h (ofUnit z) = z.1 + (h * √(dim E) / 2) • (z.2 : E) := by
    simp only [mid, ofUnit, smul_smul]; congr 2; ring
  have e := (turn_eq hD h0 z.2 (s (mid h (ofUnit z)))).2
  have p : 0 < Sampler.ZK ((h * √(dim E)) • (dim E - 1)⁻¹ • s (mid h (ofUnit z))) z.2 := Sampler.ZK_pos _ _
  change _ = f (ofUnit (stepU h s z)) * _
  rw [step_ofUnit hD h0]
  congr 2
  rw [show (ofUnit z).2 = √(dim E) • (z.2 : E) from rfl, e, rpow_def_of_pos p, m]
  simp only [DKD, List.map, Sampler.tot, Sampler.lz, Sampler.act, cod_eq hD]
  congr 1; ring

end Bridge

/-! ### The theorem -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 1 (One-step reversibility and volume Jacobian).** -/
theorem one_step (hD : 2 ≤ Module.finrank ℝ E) :
    -- (i) The motion exists for all times, and the map `Φ t` from the start to the state at the time `t` leaves the distribution invariant.
    (∀ L : E → ℝ, ContDiff ℝ 2 L → ∃ Φ : ℝ → State E → State E,
      (∀ x₀ v₀ : E, ‖v₀‖ = √(dim E) → Φ 0 (x₀, v₀) = (x₀, v₀) ∧
        Motion (score L) (fun t => (Φ t (x₀, v₀)).1) (fun t => (Φ t (x₀, v₀)).2) ∧
        ∀ x v : ℝ → E, Motion (score L) x v → x 0 = x₀ → v 0 = v₀ → ∀ t, (x t, v t) = Φ t (x₀, v₀)) ∧
      ∀ t, (equilibrium L).map (Φ t) = equilibrium L) ∧
    -- (ii) The step is undone by the same step with the opposite velocity.
    (∀ (s : E → E) (h : ℝ), 0 < h → ∀ x v x' v' : E, ‖v‖ = √(dim E) →
      step h s (x, v) = (x', v') → step h s (x', -v') = (x, -v)) ∧
    -- (iii) The step changes the volume by the factor `Z^{-(D-1)}`.
    ∀ (s : E → E) (h : ℝ), Measurable s → 0 < h → ∀ A : Set (State E), MeasurableSet A → (∀ z ∈ A, ‖z.2‖ = √(dim E)) →
      volumeOfStates E (step h s '' A) =
        ∫⁻ z in A, ENNReal.ofReal (Z h z.2 (s (mid h z)) ^ (-(dim E - 1))) ∂volumeOfStates E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have r0 := root_pos hD
  refine ⟨fun L hL => ?_, ?_, ?_⟩
  · have hF : LocallyLipschitz (fieldU (score L)) := FlowInvariance.lip_smul _ (FlowInvariance.Score.of_contDiff hL).lip
    have cs : Continuous (score L) := (FlowInvariance.Score.of_contDiff hL).lip.continuous
    obtain ⟨_, inv⟩ := FlowInvariance.prop_step hL hD
    refine ⟨fun t z => ofUnit (FlowMap.flow (fieldU (score L)) (√(dim E) * t) (toUnit e z)), fun x₀ v₀ hv => ⟨?_, ?_, ?_⟩, fun t => ?_⟩
    · change ofUnit (FlowMap.flow (fieldU (score L)) (√(dim E) * 0) (toUnit e (x₀, v₀))) = _
      rw [mul_zero, FlowMap.flow_zero hF, ofUnit_toUnit hD e (z := (x₀, v₀)) hv]
    · exact motion_of_ray hD (FlowMap.isRay_flow hF (toUnit e (x₀, v₀)))
    · intro x v m hx hv0 t
      have sp0 : ‖v 0‖ = √(dim E) := by rw [hv0, hv]
      have h1 := (ray_of_motion hD e cs m sp0).eq_flow hF (√(dim E) * t)
      simp only [mul_div_cancel_left₀ _ r0.ne', zero_div, hx, hv0] at h1
      change _ = ofUnit (FlowMap.flow (fieldU (score L)) (√(dim E) * t) (toUnit e (x₀, v₀)))
      rw [← h1, ofUnit_toUnit hD e (z := (x t, v t)) (m.speed hD cs sp0 t)]
    · have i := inv (√(dim E) * t)
      have mf : Measurable (FlowMap.flow (fieldU (score L)) (√(dim E) * t)) := FlowMap.measurable_flow_right hF _
      rw [equilibrium_eq, Measure.map_smul _ ofUnit_meas.aemeasurable]
      rw [Measure.map_smul]
      swap
      · exact (ofUnit_meas.comp (mf.comp (toUnit_meas e))).aemeasurable
      congr 1
      have mg : Measurable fun z : State E => ofUnit (FlowMap.flow (fieldU (score L)) (√(dim E) * t) (toUnit e z)) :=
        ofUnit_meas.comp (mf.comp (toUnit_meas e))
      have q : ((fun z : State E => ofUnit (FlowMap.flow (fieldU (score L)) (√(dim E) * t) (toUnit e z))) ∘ ofUnit) =
          ofUnit ∘ FlowMap.flow (fieldU (score L)) (√(dim E) * t) := funext fun z => by
        simp only [Function.comp_apply, toUnit_ofUnit hD]
      have key := Measure.map_map (μ := Sampler.rho L) mg ofUnit_meas
      rw [q, ← Measure.map_map ofUnit_meas mf] at key
      exact key.trans (congrArg (Measure.map ofUnit) i.map_eq)
  · intro s h h0 x v x' v' hv hstep
    have := step_reverse hD h0 s (z := (x, v)) hv
    rwa [hstep] at this
  · intro s h hs h0 A hA hAv
    have ms := step_meas' h hs
    have mn : Measurable fun z : State E => ((z.1, -z.2) : State E) := by fun_prop
    -- The image is a measurable set, because the step can be undone.
    have im : step h s '' A = {z | ‖z.2‖ = √(dim E)} ∩ (fun z : State E => ((step h s (z.1, -z.2)).1, -(step h s (z.1, -z.2)).2)) ⁻¹' A := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨step_speed hD h0 s (hAv w hw), ?_⟩
        rw [Set.mem_preimage, step_reverse hD h0 s (hAv w hw), neg_neg]
        exact hw
      · rintro ⟨hz, hw⟩
        refine ⟨_, hw, ?_⟩
        have hz' : ‖((z.1, -z.2) : State E).2‖ = √(dim E) := by simpa using hz
        have := step_reverse hD h0 s hz'
        simpa using this
    have mI : MeasurableSet (step h s '' A) := by
      rw [im]
      exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter (mn.comp (ms.comp mn) hA)
    have k := step_volume hD h0 hs (f := (step h s '' A).indicator 1) (measurable_one.indicator mI)
    rw [lintegral_indicator_one mI] at k
    rw [← k, ← lintegral_indicator hA]
    have sp : ∀ᵐ z ∂volumeOfStates E, ‖z.2‖ = √(dim E) := by
      rw [volumeOfStates_eq]
      exact (ae_map_iff ofUnit_meas.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr (.of_forall speed_ofUnit)
    refine lintegral_congr_ae ?_
    filter_upwards [sp] with z hz
    have iff : step h s z ∈ step h s '' A ↔ z ∈ A := by
      refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
      rintro ⟨w, hw, e⟩
      have a := step_reverse hD h0 s (hAv w hw)
      rw [e, step_reverse hD h0 s hz] at a
      obtain ⟨a1, a2⟩ := Prod.mk.inj a
      have : z = w := Prod.ext a1 (neg_injective a2)
      exact this ▸ hw
    by_cases hA' : z ∈ A
    · rw [Set.indicator_of_mem (iff.mpr hA'), Set.indicator_of_mem hA', Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem (fun h => hA' (iff.mp h)), Set.indicator_of_notMem hA', zero_mul]

end Theorem

/-- **The conditions can hold.** The function `L(x) = |x|²/2` of the standard normal target has two continuous derivatives, and its score `-x` is measurable. -/
theorem one_step_example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ContDiff ℝ 2 (fun x : E => ‖x‖ ^ 2 / 2) ∧ Measurable (score fun x : E => ‖x‖ ^ 2 / 2) :=
  ⟨(contDiff_norm_sq ℝ).div_const 2, by rw [score_normal]; exact measurable_neg⟩

end RTS.Paper.RayTracer
