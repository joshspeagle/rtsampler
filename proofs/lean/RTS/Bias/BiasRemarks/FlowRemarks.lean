import RTS.Dynamics.Flow.FlowStatements

/-!
# Claims about the flow in the running text (paper: Section 2.1)

`preserves_iff`: the flow with the bending constant `a` preserves `ρ₀` if and only if `a = 1/(D-1)`.
`divergence_zero_iff`: the same for the right-hand side of `eq:divergence`.
`eikonal`, `index`: the ray equation of geometrical optics is the equation of the flow.
`gauss_principle`: `c P_u s` is the acceleration closest to `c s` among those that keep the speed.
`microcanonical`, `microcanonical_lift`: Hamilton's equations of `a L(x) + log |p|` give the flow in the arc length `dt = dτ/|p|`.
`bounce_balance`: the reflection rates of the Bouncy Particle Sampler supply the term that the turning of the flow supplies.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextCleanFlow

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowLaplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem openPos_unif : IsOpenPosMeasure (unif E) := by
  unfold unif
  exact isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

/-- A score that vanishes everywhere has no normalisable density. -/
theorem score_ne_zero {L : E → ℝ} {s : E → E} (h : Score L s) [Nontrivial E]
    (hi : Integrable fun x => exp (-L x)) : ∃ x, s x ≠ 0 := by
  by_contra! h0
  have hf : ∀ x, HasFDerivAt L (0 : E →L[ℝ] ℝ) x := fun x => by
    have := (h.grad x).hasFDerivAt
    rw [h0 x, neg_zero, map_zero] at this
    exact this
  have hc : ∀ x, L x = L 0 := fun x =>
    is_const_of_fderiv_eq_zero (fun x => (hf x).differentiableAt) (fun x => (hf x).fderiv) x 0
  have h1 : Integrable (fun _ : E => exp (-L 0)) := by
    refine hi.congr (.of_forall fun x => ?_)
    simp only [hc x]
  have := (integrable_const_iff.mp h1).resolve_left (exp_pos _).ne'
  have h2 := this.measure_univ_lt_top
  rw [measure_univ_of_isAddLeftInvariant] at h2
  exact lt_irrefl _ h2

/-- If the time-`t` map of the flow with bending constant `a` preserves `ρ₀`, then `a (D-1) = 1` or `L` has the
same value at the two ends of every ray. -/
theorem ends_eq {L : E → ℝ} {s : E → E} (h : Score L s) {a t : ℝ}
    (hp : MeasurePreserving (flow (fun x => a • s x) t) (rho L) (rho L)) (z : Phase E) :
    (a * cod E - 1) * (L (flow (fun x => a • s x) t z).1 - L z.1) = 0 := by
  have hF := lip_smul a h.lip
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun x =>
    (hasGradientAt_iff_hasFDerivAt.mp (h.grad x)).continuousAt
  have cφ := continuous_flow_right hF t
  have c1 : Continuous fun z : Phase E => L (flow (fun x => a • s x) t z).1 := cL.comp (continuous_fst.comp cφ)
  have c2 : Continuous fun z : Phase E => L z.1 := cL.comp continuous_fst
  have hJ : ∀ f : Phase E → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (flow (fun x => a • s x) t z) *
        ENNReal.ofReal (exp (L (flow (fun x => a • s x) t z).1 - L z.1)) ∂(volume.prod (unif E)) =
      ∫⁻ z, f z ∂(volume.prod (unif E)) := by
    intro f hf
    have mg : Measurable fun z : Phase E => f z * ENNReal.ofReal (exp (L z.1)) :=
      hf.mul c2.measurable.exp.ennreal_ofReal
    have mg2 : Measurable fun z : Phase E => f (flow (fun x => a • s x) t z) *
        ENNReal.ofReal (exp (L (flow (fun x => a • s x) t z).1)) := mg.comp cφ.measurable
    have e1 := hp.lintegral_comp mg
    rw [lintegral_rho cL.measurable mg, lintegral_rho cL.measurable mg2] at e1
    calc _ = ∫⁻ z : Phase E, ENNReal.ofReal (exp (-L z.1)) * (f (flow (fun x => a • s x) t z) *
          ENNReal.ofReal (exp (L (flow (fun x => a • s x) t z).1))) ∂(volume.prod (unif E)) := by
          refine lintegral_congr fun z => ?_
          rw [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; ring
      _ = _ := e1
      _ = _ := by
          refine lintegral_congr fun z => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
            ENNReal.ofReal_one, mul_one]
  have key := flow_energy_zero hF (h.pot a) t ((c1.sub c2).measurable.exp) (fun _ => exp_pos _) hJ
  have h2 : ∀ᵐ z ∂((volume : Measure E).prod (unif E)),
      (a * cod E - 1) * (L (flow (fun x => a • s x) t z).1 - L z.1) = 0 := by
    filter_upwards [key] with z hz
    rw [← exp_add, ← exp_sub, log_exp] at hz
    simp only [Pi.sub_apply] at hz
    linear_combination hz
  have := openPos_unif (E := E)
  have c3 : Continuous fun z : Phase E => (a * cod E - 1) * (L (flow (fun x => a • s x) t z).1 - L z.1) :=
    continuous_const.mul (c1.sub c2)
  exact congrFun ((c3.ae_eq_iff_eq _ continuous_const).mp h2) z

/-- Section 2.1: requiring that the flow `x' = u`, `u' = a P_u s(x)` preserves `ρ₀ = π ⊗ Unif` fixes the bending constant
`a = 1/(D-1)`, for every single normalisable target. -/
theorem preserves_iff {L : E → ℝ} {s : E → E} (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E)
    (hi : Integrable fun x => exp (-L x)) (a : ℝ) :
    (∀ t, MeasurePreserving (flow (fun x => a • s x) t) (rho L) (rho L)) ↔ a = 1 / ((Module.finrank ℝ E : ℝ) - 1) := by
  have hc : (cod E : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    unfold cod; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc0 : (cod E : ℝ) ≠ 0 := by
    have : 1 ≤ cod E := by unfold cod; omega
    positivity
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [← hc]
  constructor
  · intro hp
    by_contra hne
    have hne' : a * cod E - 1 ≠ 0 := fun h0 => hne (by field_simp; linarith)
    obtain ⟨x, hx⟩ := score_ne_zero h hi
    have hu : ‖‖s x‖⁻¹ • s x‖ = 1 := norm_smul_inv_norm hx
    let z : Phase E := (x, ⟨‖s x‖⁻¹ • s x, by simpa using hu⟩)
    have hF := lip_smul a h.lip
    have d := (isRay_flow hF z).comp_deriv (fun x => (h.grad x).hasFDerivAt) 0
    have e : (fun t => L (flow (fun x => a • s x) t z).1) = fun _ => L z.1 := by
      funext t
      exact sub_eq_zero.mp ((mul_eq_zero.mp (ends_eq h (hp t) z)).resolve_left hne')
    rw [e] at d
    have d0 := d.unique (hasDerivAt_const (0 : ℝ) (L z.1))
    rw [flow_zero hF, InnerProductSpace.toDual_apply_apply, inner_neg_left, neg_eq_zero] at d0
    have : ⟪s x, ‖s x‖⁻¹ • s x⟫ = ‖s x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hx]
    exact hx (norm_eq_zero.mp (this.symm.trans d0))
  · intro ha t
    subst ha
    simpa [one_div] using flow_target h hD t

/-- The right-hand side of `eq:divergence` vanishes at all points if and only if `a = 1/(D-1)`. -/
theorem divergence_zero_iff {L : E → ℝ} {s : E → E} (h : Score L s) (hD : 2 ≤ Module.finrank ℝ E)
    (hi : Integrable fun x => exp (-L x)) (a : ℝ) :
    (∀ (x : E) (u : Dir E), (1 - a * ((Module.finrank ℝ E : ℝ) - 1)) * exp (-L x) * ⟪(u : E), s x⟫ = 0) ↔
      a = 1 / ((Module.finrank ℝ E : ℝ) - 1) := by
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  constructor
  · intro h0
    obtain ⟨x, hx⟩ := score_ne_zero h hi
    have hu : ‖‖s x‖⁻¹ • s x‖ = 1 := norm_smul_inv_norm hx
    have := h0 x ⟨‖s x‖⁻¹ • s x, by simpa using hu⟩
    have e : ⟪‖s x‖⁻¹ • s x, s x⟫ = ‖s x‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hx]
    simp only [e, mul_eq_zero, (exp_pos _).ne', norm_eq_zero, hx, or_false] at this
    field_simp; linarith
  · intro ha x u
    rw [ha, one_div, inv_mul_cancel₀ hn.ne']; ring

end measure

/-! ### Four-way equivalence -/

/-- Item (1), geometrical optics: along a curve of unit speed the ray equation `d(n u)/dℓ = ∇n` of a medium with refractive
index `n > 0` is the equation `x' = u`, `u' = P_u ∇ log n`. -/
theorem eikonal {n : E → ℝ} {n' : E → E} [CompleteSpace E] (n0 : ∀ x, 0 < n x) (dn : ∀ x, HasGradientAt n (n' x) x)
    (γ : ℝ → Phase E) :
    (∀ t, HasDerivAt (fun t => (γ t).1) ((γ t).2 : E) t ∧
      HasDerivAt (fun t => n (γ t).1 • ((γ t).2 : E)) (n' (γ t).1) t) ↔ IsRay (fun x => (n x)⁻¹ • n' x) γ := by
  have dN : (∀ t, HasDerivAt (fun t => (γ t).1) ((γ t).2 : E) t) →
      ∀ t, HasDerivAt (fun t => n (γ t).1) ⟪n' (γ t).1, ((γ t).2 : E)⟫ t := fun hx t => by
    have := (dn (γ t).1).hasFDerivAt.comp_hasDerivAt t (hx t)
    simpa [Function.comp_def] using this
  constructor
  · intro h t
    refine ⟨(h t).1, ?_⟩
    have hN := dN (fun t => (h t).1) t
    have d := (hN.inv (n0 _).ne').smul (h t).2
    have e : (fun t => (n (γ t).1)⁻¹ • n (γ t).1 • ((γ t).2 : E)) = fun t => ((γ t).2 : E) := by
      funext t; rw [smul_smul, inv_mul_cancel₀ (n0 _).ne', one_smul]
    have d' := d
    simp only [Pi.inv_apply] at d'
    change HasDerivAt (fun t => (n (γ t).1)⁻¹ • n (γ t).1 • ((γ t).2 : E)) _ t at d'
    rw [e] at d'
    refine d'.congr_deriv ?_
    rw [tang, real_inner_smul_right, real_inner_comm ((γ t).2 : E)]
    have := (n0 (γ t).1).ne'
    match_scalars <;> field_simp
  · intro h t
    refine ⟨(h t).1, ?_⟩
    have hN := dN (fun t => (h t).1) t
    refine (hN.smul (h t).2).congr_deriv ?_
    rw [tang, real_inner_smul_right, real_inner_comm ((γ t).2 : E)]
    have := (n0 (γ t).1).ne'
    match_scalars <;> field_simp
    ring

/-- With `n = π^{1/(D-1)}` the field `∇ log n = ∇n/n` is `c s`. -/
theorem index [CompleteSpace E] {L : E → ℝ} {s : E → E} (h : ∀ x, HasGradientAt L (-(s x)) x) (a : ℝ) (x : E) :
    HasGradientAt (fun x => exp (-L x) ^ a) ((exp (-L x) ^ a) • a • s x) x ∧
      (exp (-L x) ^ a)⁻¹ • ((exp (-L x) ^ a) • a • s x) = a • s x := by
  refine ⟨?_, by rw [smul_smul, inv_mul_cancel₀ (rpow_pos_of_pos (exp_pos _) _).ne', one_smul]⟩
  have e : (fun x => exp (-L x) ^ a) = fun x => exp (-(a * L x)) := by
    funext x; rw [← exp_mul]; ring_nf
  have e' : exp (-L x) ^ a = exp (-(a * L x)) := congrFun e x
  rw [e, e', hasGradientAt_iff_hasFDerivAt]
  have := ((hasGradientAt_iff_hasFDerivAt.mp (h x)).const_mul a).neg.exp
  refine this.congr_fderiv ?_
  ext v
  simp [real_inner_smul_left]

/-- Item (2), Gauss's principle of least constraint: among the accelerations `b` with `b · u = 0`, which keep the speed
`|u| = 1`, the vector `w - (u·w) u = P_u w` is the only one at the smallest distance from the unconstrained acceleration `w`. -/
theorem gauss_principle (w : E) {u : E} (hu : ‖u‖ = 1) :
    ⟪u, tang w u⟫ = 0 ∧ ∀ b, ⟪u, b⟫ = 0 → ‖tang w u - w‖ ≤ ‖b - w‖ ∧ (‖b - w‖ ≤ ‖tang w u - w‖ → b = tang w u) := by
  have h0 : ⟪u, tang w u⟫ = 0 := by rw [inner_tang, hu]; ring
  have key : ∀ b, ⟪u, b⟫ = 0 → ‖b - w‖ ^ 2 = ‖b - tang w u‖ ^ 2 + ‖tang w u - w‖ ^ 2 := by
    intro b hb
    have e : b - w = (b - tang w u) + (tang w u - w) := by abel
    have o : ⟪b - tang w u, tang w u - w⟫ = 0 := by
      have : tang w u - w = -(⟪u, w⟫ • u) := by rw [tang]; abel
      rw [this, inner_neg_right, real_inner_smul_right, inner_sub_left, real_inner_comm u b, hb,
        real_inner_comm u (tang w u), h0]; ring
    rw [e, norm_add_sq_real, o]; ring
  refine ⟨h0, fun b hb => ⟨?_, fun hle => ?_⟩⟩
  · exact le_of_sq_le_sq (by have := key b hb; nlinarith [sq_nonneg ‖b - tang w u‖]) (norm_nonneg _)
  · have h1 := key b hb
    have h2 : ‖b - w‖ ^ 2 ≤ ‖tang w u - w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h3 : ‖b - tang w u‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))

/-- The gradient of `log |p|` is `p/|p|²`, so the equations of motion of `H(x, p) = a L(x) + log |p|` are `x' = p/|p|²` and
`p' = -a ∇L(x)`. -/
theorem grad_log_norm [CompleteSpace E] {p : E} (hp : p ≠ 0) :
    HasGradientAt (fun p : E => log ‖p‖) ((‖p‖ ^ 2)⁻¹ • p) p := by
  have hn := norm_ne_zero_iff.mpr hp
  have e : (fun p : E => log ‖p‖) = fun p => (1 / 2 : ℝ) * log (‖p‖ ^ 2) := by
    funext p; rw [log_pow]; push_cast; ring
  rw [e, hasGradientAt_iff_hasFDerivAt]
  have := (((hasStrictFDerivAt_norm_sq p).hasFDerivAt).log (pow_ne_zero 2 hn)).const_mul (1 / 2 : ℝ)
  refine this.congr_fderiv ?_
  ext v
  simp [real_inner_smul_left]
  ring

/-- Item (3), microcanonical dynamics. Let `(x, p)` solve Hamilton's equations of `a L(x) + log |p|`. Then `(x, p/|p|)` follows the field
of the flow with bending constant `a`, times the speed `1/|p|`. -/
theorem microcanonical {s : E → E} {a : ℝ} {x p : ℝ → E} {τ : ℝ} (hp : p τ ≠ 0)
    (dx : HasDerivAt x ((‖p τ‖ ^ 2)⁻¹ • p τ) τ) (dp : HasDerivAt p (a • s (x τ)) τ) :
    HasDerivAt x (‖p τ‖⁻¹ • (‖p τ‖⁻¹ • p τ)) τ ∧
      HasDerivAt (fun τ => ‖p τ‖⁻¹ • p τ) (‖p τ‖⁻¹ • tang (a • s (x τ)) (‖p τ‖⁻¹ • p τ)) τ := by
  have hn := norm_ne_zero_iff.mpr hp
  refine ⟨by rw [smul_smul, ← sq, inv_pow]; exact dx, ?_⟩
  have d1 : HasDerivAt (fun τ => ‖p τ‖) (⟪p τ, a • s (x τ)⟫ / ‖p τ‖) τ := by
    have := (dp.norm_sq).sqrt (pow_ne_zero 2 hn)
    simp only [sqrt_sq (norm_nonneg _)] at this
    refine this.congr_deriv ?_
    field_simp
  refine ((d1.inv hn).smul dp).congr_deriv ?_
  rw [tang, real_inner_smul_left]
  simp only [Pi.inv_apply]
  match_scalars <;> field_simp

/-- In the arc length `t` with `dt = dτ/|p|` the solution is a ray of the flow with bending constant `a`. -/
theorem microcanonical_ray {s : E → E} {a : ℝ} {x p : ℝ → E} (hp : ∀ τ, p τ ≠ 0)
    (dx : ∀ τ, HasDerivAt x ((‖p τ‖ ^ 2)⁻¹ • p τ) τ) (dp : ∀ τ, HasDerivAt p (a • s (x τ)) τ)
    {θ : ℝ → ℝ} (dθ : ∀ t, HasDerivAt θ ‖p (θ t)‖ t) :
    IsRay (fun x => a • s x) fun t => (x (θ t),
      (⟨‖p (θ t)‖⁻¹ • p (θ t), by simpa using norm_smul_inv_norm (𝕜 := ℝ) (hp (θ t))⟩ : Dir E)) := by
  intro t
  have hn := norm_ne_zero_iff.mpr (hp (θ t))
  obtain ⟨h1, h2⟩ := microcanonical (hp (θ t)) (dx _) (dp _)
  refine ⟨(h1.scomp t (dθ t)).congr_deriv ?_, (h2.scomp t (dθ t)).congr_deriv ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Conversely every ray `(x, u)` of the flow lifts to the momentum `p = e^{H - a L(x)} u`, on which `a L + log |p| = H`,
and `(x, p)` solves Hamilton's equations in the time `dτ = |p| dt`. -/
theorem microcanonical_lift [CompleteSpace E] {L : E → ℝ} {s : E → E} (h : ∀ x, HasGradientAt L (-(s x)) x) {a : ℝ} (H : ℝ)
    {γ : ℝ → Phase E} (hγ : IsRay (fun x => a • s x) γ) {p : ℝ → E}
    (hp : p = fun t => exp (H - a * L (γ t).1) • ((γ t).2 : E)) (t : ℝ) :
    p t ≠ 0 ∧ a * L (γ t).1 + log ‖p t‖ = H ∧
      HasDerivAt (fun t => (γ t).1) (‖p t‖ • ((‖p t‖ ^ 2)⁻¹ • p t)) t ∧
      HasDerivAt p (‖p t‖ • (a • s (γ t).1)) t := by
  have hu : ‖((γ t).2 : E)‖ = 1 := norm_dir _
  have hn : ‖p t‖ = exp (H - a * L (γ t).1) := by
    rw [hp]; simp only [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have h0 : ‖p t‖ ≠ 0 := by rw [hn]; exact (exp_pos _).ne'
  refine ⟨norm_ne_zero_iff.mp h0, by rw [hn, log_exp]; ring, ?_, ?_⟩
  · refine (hγ t).1.congr_deriv ?_
    have : p t = ‖p t‖ • ((γ t).2 : E) := by rw [hn, hp]
    rw [smul_smul]
    nth_rewrite 3 [this]
    rw [smul_smul]
    have : ‖p t‖ * (‖p t‖ ^ 2)⁻¹ * ‖p t‖ = 1 := by field_simp
    rw [this, one_smul]
  · have dL := hγ.comp_deriv (fun x => (h x).hasFDerivAt) t
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left] at dL
    have d := (((dL.const_mul a).const_sub H).exp).smul (hγ t).2
    rw [hp] at hn ⊢
    rw [hn]
    refine d.congr_deriv ?_
    rw [tang, real_inner_smul_right, real_inner_comm ((γ t).2 : E)]
    module

/-- Item (4), piecewise deterministic samplers: the Bouncy Particle Sampler reflects `u` to `R u = u - 2 (u·w) w/|w|²`, `w = s(x)`, at the
rate `max 0 (-(u·w))`. The rate of arrivals at `u` minus the rate of departures from `u` is `u·w`, the term
`-div_S(c P_u s) = u·s` that the turning supplies in `eq:divergence`. -/
theorem bounce_balance {w : E} (hw : w ≠ 0) (u : E) :
    max 0 (-⟪u - (2 * ⟪u, w⟫ / ‖w‖ ^ 2) • w, w⟫) - max 0 (-⟪u, w⟫) = ⟪u, w⟫ := by
  have hn := norm_ne_zero_iff.mpr hw
  have e : -⟪u - (2 * ⟪u, w⟫ / ‖w‖ ^ 2) • w, w⟫ = ⟪u, w⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp; ring
  rw [e]
  rcases le_total 0 ⟪u, w⟫ with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

end RTS.TextCleanFlow
