import RTS.Bias.Shadow.CompositionSmoothness

/-!
# The shadow density (paper: `thm:shadow`, `prop:palindromic`)

The step is `FlowSteps.st F l`, the pass of `Sampler` over a list `l` of drifts and exact kicks with the field
`F = c s`, and `jac F l` is its Jacobian with respect to `dx du` (`change_of_variables`). `defect ρ F l` is the
one-step defect `-log (ρ(Ψ z) Jac(z) / ρ(z))` of a density `ρ`. `shadow_bound` bounds the defect of a pair of
flows by `C |h|⁵` on compact sets, and `defect_eq` identifies it with the defect of the ray tracer. The
statements of the paper are in `ShadowThm`, and `F₃` is in `ShadowThird`.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal
open RTS.ShadowTaylor RTS.ShadowWord RTS.ShadowDensity RTS.ShadowSmooth RTS.Sampler RTS.FlowSteps RTS.KdkGeneral

namespace RTS.ShadowMain

/-! ### The bound for a pair of flows -/

section abstract
variable {X : Type*} [TopologicalSpace X] (P : Pair X)

theorem run_zero (l : List Sub) (z : X) : P.run 0 l z = z := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih =>
    have : P.act 0 m z = z := by cases m <;> simp [Pair.act, P.A0, P.B0]
    rw [Pair.run, this, ih]

theorem continuous_run (l : List Sub) : Continuous fun p : ℝ × X => P.run p.1 l p.2 := by
  induction l with
  | nil => exact continuous_snd
  | cons m l ih =>
    have h : Continuous fun p : ℝ × X => P.act p.1 m p.2 := by
      cases m with
      | drift a => exact P.contA.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)
      | kick a => exact P.contB.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)
    exact ih.comp (continuous_fst.prodMk h)

/-- The compact set that a step of size `|h| ≤ 1` can reach from `U`. -/
def reach (l : List Sub) (U : Set X) : Set X := (fun p : ℝ × X => P.run p.1 l p.2) '' (Icc (-1) 1 ×ˢ U)

theorem isCompact_reach (l : List Sub) {U : Set X} (hU : IsCompact U) : IsCompact (reach P l U) :=
  (isCompact_Icc.prod hU).image (continuous_run P l)

theorem subset_reach (l : List Sub) (U : Set X) : U ⊆ reach P l U := fun z hz =>
  ⟨(0, z), ⟨by norm_num, hz⟩, run_zero P l z⟩

theorem mem_reach (l : List Sub) {U : Set X} {z : X} (hz : z ∈ U) {t : ℝ} (ht : |t| ≤ 1) :
    P.run t l z ∈ reach P l U := ⟨(t, z), ⟨abs_le.mp ht, hz⟩, rfl⟩

theorem tendsto_run (l : List Sub) (z : X) : Tendsto (fun t => P.run t l z) (𝓝 0) (𝓝 z) := by
  have := ((continuous_run P l).comp (continuous_id.prodMk (continuous_const (y := z)))).tendsto 0
  simpa [Function.comp_def, run_zero] using this

/-- `prop:palindromic` for a pair of flows. The expansion `hE` is supplied by the smoothness of the flows. -/
theorem shadow_bound {l : List Sub} (hl : l.reverse = l) (hp : (path l).p = 1) (hr : (path l).r = 1)
    (hE : ∀ K, IsCompact K → Exp K 5 fun z t => P.dfc (alpha l) (beta l) l t z) {U : Set X} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ U, ∀ t, |t| ≤ 1 → |P.dfc (alpha l) (beta l) l t z| ≤ C * |t| ^ 5 := by
  refine odd_gain (K := U) (K' := reach P l U) (n := 4) (m := 3) (by decide) (by omega)
    (hE _ (isCompact_reach P l hU)) (subset_reach P l U) (Ψ := fun t z => P.run t l z) (δ := 1) one_pos
    (fun z hz t ht => mem_reach P l hz ht) (fun z _ => tendsto_run P l z) (fun z _ => ?_)
    (fun z _ t => P.dfc_rev _ _ hl t z)
  obtain ⟨ε, h1, h2⟩ := defect_o P hp hr (half_of_palindrome hl hp hr) z
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [h2 t]; field_simp

/-- The leading term of the energy error, uniformly on compact sets. -/
theorem energy_bound {l : List Sub} (hp : (path l).p = 1) (hr : (path l).r = 1) (hM : (path l).M = 1 / 2)
    {U : Set X} (hE : Exp U 4 fun z t => P.eng t l z) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ U, ∀ t, |t| ≤ 1 → |P.eng t l z -
      (alpha l * P.qAA z + (alpha l - beta l) * P.qAB z - beta l * P.qBB z) * t ^ 3| ≤ C * |t| ^ 4 := by
  refine leading (n := 3) hE _ fun z _ => ?_
  obtain ⟨ε, h1, h2⟩ := energy_o P hp hr hM z
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [h2 t]; field_simp; ring

end abstract

/-! ### Drift and kick arcs -/

theorem path_sums (l : List Sub) : (path l).p = dsum l ∧ (path l).r = ksum l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons m l ih =>
    obtain ⟨a, b, -⟩ := path_append [m] l
    rw [show m :: l = [m] ++ l from rfl, a, b, ih.1, ih.2]
    cases m <;> simp [path, ShadowWord.Path.add, dsum, ksum]

section density
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Jacobian of a pass with respect to `dx du`. -/
noncomputable def jac [FiniteDimensional ℝ E] (F : E → E) (l : List Sub) (z : Phase E) : ℝ :=
  exp (-(cod E * lt F l z))

/-- The one-step defect of a density `ρ` with respect to `dx du`. -/
noncomputable def defect [FiniteDimensional ℝ E] (ρ : Phase E → ℝ) (F : E → E) (l : List Sub) (z : Phase E) : ℝ :=
  -log (ρ (st F l z) * jac F l z / ρ z)

/-- The density `e^{-L} e^{-h² φ}` with respect to `dx du`. -/
noncomputable def dens (L : E → ℝ) (φ : Phase E → ℝ) (h : ℝ) (z : Phase E) : ℝ := exp (-L z.1) * exp (-(h ^ 2 * φ z))

variable [FiniteDimensional ℝ E]

/-- `jac` is the Jacobian: `∫ f(Ψ z) Jac(z) dz = ∫ f dz` with `dz = dx du`. -/
theorem change_of_variables [MeasurableSpace E] [BorelSpace E] {F : E → E} (hF : Measurable F) (l : List Sub)
    {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (st F l z) * ENNReal.ofReal (jac F l z) ∂(volume.prod (unif E)) = ∫⁻ z, f z ∂(volume.prod (unif E)) :=
  lintegral_run (B := Unit) (g := fun _ => F) (hF.comp measurable_fst) _ hf

/-- A step pushes the density `ρ` to `ρ e^{𝔡} ∘ Ψ⁻¹`, that is `∫ f(Ψ z) e^{-𝔡(z)} ρ(z) dz = ∫ f ρ dz`. -/
theorem defect_push [MeasurableSpace E] [BorelSpace E] {F : E → E} (hF : Measurable F) (l : List Sub)
    {ρ : Phase E → ℝ} (h0 : ∀ z, 0 < ρ z) (hρ : Measurable ρ) {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (st F l z) * ENNReal.ofReal (exp (-defect ρ F l z) * ρ z) ∂(volume.prod (unif E)) =
      ∫⁻ z, f z * ENNReal.ofReal (ρ z) ∂(volume.prod (unif E)) := by
  have m1 : Measurable fun z => f z * ENNReal.ofReal (ρ z) := hf.mul hρ.ennreal_ofReal
  refine Eq.trans ?_ (change_of_variables hF l m1)
  refine lintegral_congr fun z => ?_
  have hj : 0 < jac F l z := exp_pos _
  have e : exp (-defect ρ F l z) * ρ z = ρ (st F l z) * jac F l z := by
    rw [defect, neg_neg, exp_log (div_pos (mul_pos (h0 _) hj) (h0 z)), div_mul_cancel₀ _ (h0 z).ne']
  rw [e, ENNReal.ofReal_mul (h0 _).le, mul_assoc]

variable {L : E → ℝ} {s : E → E}

theorem st_cons (F : E → E) (m : Sub) (l : List Sub) (z : Phase E) :
    st F (m :: l) z = st F l (act (fun _ : Unit => F) (m, ()) z) := rfl

theorem lt_cons (F : E → E) (m : Sub) (l : List Sub) (z : Phase E) :
    lt F (m :: l) z = lz (fun _ : Unit => F) (m, ()) z + lt F l (act (fun _ : Unit => F) (m, ()) z) := rfl

/-- One sub-move of the pair is the sub-move of `Sampler` with the arc `t a`. -/
theorem act_eq (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) (t : ℝ) (m : Sub) (z : Phase E) :
    (pr h hc).act t m z = act (fun _ : Unit => fld s) (scale t m, ()) z ∧
      (pr h hc).en t m z = L (act (fun _ : Unit => fld s) (scale t m, ()) z).1 - L z.1 +
        cod E * lz (fun _ : Unit => fld s) (scale t m, ()) z := by
  cases m with
  | drift b =>
    have e1 : act (fun _ : Unit => fld s) (scale t (.drift b), ()) z = (z.1 + (t * b) • (z.2 : E), z.2) := rfl
    have e2 : lz (fun _ : Unit => fld s) (scale t (.drift b), ()) z = 0 := rfl
    rw [e1, e2, mul_zero, add_zero]
    exact ⟨rfl, rfl⟩
  | kick b =>
    have e1 : act (fun _ : Unit => fld s) (scale t (.kick b), ()) z = (z.1, KK ((t * b) • fld s z.1) z.2) := rfl
    have e2 : lz (fun _ : Unit => fld s) (scale t (.kick b), ()) z = log (ZK ((t * b) • fld s z.1) z.2) := rfl
    rw [e1, e2, sub_self, zero_add]
    exact ⟨rfl, rfl⟩

/-- The abstract composition is the pass of `Sampler`, and its energy is the energy error. -/
theorem run_eq (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) (t : ℝ) (l : List Sub) (z : Phase E) :
    (pr h hc).run t l z = st (fld s) (l.map (scale t)) z ∧
      (pr h hc).eng t l z = L (st (fld s) (l.map (scale t)) z).1 - L z.1 +
        cod E * lt (fld s) (l.map (scale t)) z := by
  induction l generalizing z with
  | nil => exact ⟨rfl, by simp [Pair.eng, st, lt, run, tot]⟩
  | cons m l ih =>
    obtain ⟨a, b⟩ := act_eq h hc t m z
    obtain ⟨c, d⟩ := ih ((pr h hc).act t m z)
    rw [List.map_cons, st_cons, lt_cons, Pair.run, Pair.eng, c, d, b, a]
    exact ⟨rfl, by ring⟩

/-- `φ` with the constants `α`, `β`, for a score `s` and a Hessian `H`:
`α uᵀ H u + β c |P_u s|²`. -/
noncomputable def phiW (α β : ℝ) (H : E → E →L[ℝ] E) (s : E → E) (z : Phase E) : ℝ :=
  α * ⟪(z.2 : E), H z.1 z.2⟫ + β * ((cod E : ℝ)⁻¹ * perp (z.2 : E) (s z.1))

omit [FiniteDimensional ℝ E] in
theorem perp_eq (u : Dir E) (w : E) : perp (u : E) w = ‖w‖ ^ 2 - ⟪w, (u : E)⟫ ^ 2 := by
  rw [perp, norm_sub_sq_real, norm_smul, inner_smul_right, norm_dir, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  ring

theorem phi_eq (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) (α β : ℝ) :
    (pr h hc).phi α β = phiW α β (fun x => -(fderiv ℝ s x)) s := by
  funext z
  change -α * q1 s z.1 z.2 + β * q2 s z.1 z.2 = _
  rw [phiW, perp_eq, q1, q2, neg_apply_eq, inner_neg_right, real_inner_comm]
  ring
where
  neg_apply_eq : ∀ {x v : E}, (-(fderiv ℝ s x)) v = -(fderiv ℝ s x v) := rfl

/-- The defect of `e^{-h² φ} ρ₀` under a composition is the quantity bounded in `ShadowWord`. -/
theorem defect_eq (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) (α β t : ℝ) (l : List Sub) (z : Phase E) :
    defect (dens L (phiW α β (fun x => -(fderiv ℝ s x)) s) t) (fld s) (l.map (scale t)) z =
      (pr h hc).dfc α β l t z := by
  obtain ⟨a, b⟩ := run_eq h hc t l z
  rw [Pair.dfc, a, b, phi_eq, defect, dens, dens, jac]
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_sub, log_exp]
  ring

end density

end RTS.ShadowMain
