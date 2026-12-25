import RTS.Bias.BiasRemarks.KickRemarks
import RTS.Bias.BiasRemarks.FlowRemarks

/-!
# Unrefreshed trajectories on spherically symmetric targets (paper: Section 2.2, after `def:chain`, and Section 2.4)

`run_mem_span`: with a radial field every composition of drifts and kicks stays in the plane of `x₀` and `u₀`.
`orientation`: it also keeps the sign of every component of `x ∧ u`, so the sense of rotation in that plane is fixed.
`not_ergodic`: without refreshes `ρ₀` is therefore not ergodic. There is a set `A` with `0 < ρ₀(A) ≤ 1/2` that every trajectory leaves invariant.
`refresh_needed`: the statement for the exact score of a potential `L(x) = g(|x|²)`.
`circular_radius`: on the Gaussian the flow has a ray of constant radius `r` only for `r² = D - 1`.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextCleanPlane

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowLaplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- A field that points along the radius at every position. -/
def Radial (g : B → E → E) : Prop := ∀ b x, ∃ r : ℝ, g b x = r • x

theorem act_mem_span {g : B → E → E} (hg : Radial g) (m : Sub × B) (z : Phase E) (P : Submodule ℝ E)
    (h : z.1 ∈ P ∧ (z.2 : E) ∈ P) : (act g m z).1 ∈ P ∧ ((act g m z).2 : E) ∈ P := by
  obtain ⟨m, b⟩ := m
  cases m with
  | drift a => exact ⟨P.add_mem h.1 (P.smul_mem a h.2), h.2⟩
  | kick a =>
    refine ⟨h.1, ?_⟩
    have h1 := TextCleanKick.mem_span (a • g b z.1) z.2
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℝ {(z.2 : E), a • g b z.1} ≤ P) h1
    rintro v (rfl | rfl)
    · exact h.2
    · obtain ⟨r, hr⟩ := hg b z.1
      rw [hr]; exact P.smul_mem _ (P.smul_mem _ h.1)

/-- A radial field, exact or noisy, confines an unrefreshed trajectory to the plane of `x₀` and `u₀`. -/
theorem run_mem_span {g : B → E → E} (hg : Radial g) (l : List (Sub × B)) (z : Phase E) :
    (run g l z).1 ∈ Submodule.span ℝ {z.1, (z.2 : E)} ∧ ((run g l z).2 : E) ∈ Submodule.span ℝ {z.1, (z.2 : E)} := by
  have key : ∀ (l : List (Sub × B)) (w : Phase E) (P : Submodule ℝ E), w.1 ∈ P ∧ (w.2 : E) ∈ P →
      (run g l w).1 ∈ P ∧ ((run g l w).2 : E) ∈ P := by
    intro l
    induction l with
    | nil => intro w P h; exact h
    | cons m l ih => intro w P h; exact ih _ P (act_mem_span hg m w P h)
  exact key l z _ ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩

/-- The component of `x ∧ u` along `a ∧ b`. -/
noncomputable def wedge (a b : E) (z : Phase E) : ℝ := ⟪z.1, a⟫ * ⟪(z.2 : E), b⟫ - ⟪z.1, b⟫ * ⟪(z.2 : E), a⟫

/-- A drift keeps `x ∧ u`, and a kick along the radius divides it by `Z > 0`. -/
theorem orientation {g : B → E → E} (hg : Radial g) (l : List (Sub × B)) (z : Phase E) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b, wedge a b (run g l z) = r * wedge a b z := by
  have one : ∀ (m : Sub × B) (z : Phase E), ∃ r : ℝ, 0 < r ∧ ∀ a b, wedge a b (act g m z) = r * wedge a b z := by
    rintro ⟨m, b⟩ z
    cases m with
    | drift t =>
      refine ⟨1, one_pos, fun a b => ?_⟩
      simp only [wedge, act, inner_add_left, real_inner_smul_left]; ring
    | kick t =>
      obtain ⟨r, hr⟩ := hg b z.1
      refine ⟨(ZK (t • g b z.1) z.2)⁻¹, inv_pos.mpr (ZK_pos _ _), fun p q => ?_⟩
      have hk : ∃ k : ℝ, ((act g (.kick t, b) z).2 : E) = (ZK (t • g b z.1) z.2)⁻¹ • ((z.2 : E) + k • z.1) := by
        refine ⟨(sinh ‖t • g b z.1‖ + (cosh ‖t • g b z.1‖ - 1) * ⟪(z.2 : E), ‖t • g b z.1‖⁻¹ • t • g b z.1⟫) *
          (‖t • g b z.1‖⁻¹ * (t * r)), ?_⟩
        change kick ‖t • g b z.1‖ (‖t • g b z.1‖⁻¹ • t • g b z.1) (z.2 : E) = _
        unfold kick ZK
        set n := ‖t • g b z.1‖
        set v := ⟪(z.2 : E), n⁻¹ • t • g b z.1⟫
        congr 2
        rw [hr]
        simp only [smul_smul, mul_assoc]
      obtain ⟨k, hk⟩ := hk
      have h1 : (act g (.kick t, b) z).1 = z.1 := rfl
      simp only [wedge, hk, h1, real_inner_smul_left, inner_add_left]; ring
  induction l generalizing z with
  | nil => exact ⟨1, one_pos, fun a b => by simp [run]⟩
  | cons m l ih =>
    obtain ⟨r, hr, h⟩ := one m z
    obtain ⟨r', hr', h'⟩ := ih (act g m z)
    exact ⟨r' * r, mul_pos hr' hr, fun a b => by rw [run, h', h]; ring⟩

section measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Without refreshes the ray tracer is not ergodic on any spherically symmetric target: the set `A` of phases with positive orientation in a
fixed plane is invariant under every trajectory, and its probability under `ρ₀` lies in `(0, 1/2]`. -/
theorem not_ergodic {g : B → E → E} (hg : Radial g) {L : E → ℝ} (hL : Continuous L) (hD : 2 ≤ Module.finrank ℝ E)
    [IsProbabilityMeasure (rho L)] :
    ∃ A : Set (Phase E), IsOpen A ∧ (∀ l : List (Sub × B), run g l ⁻¹' A = A) ∧ 0 < rho L A ∧ rho L A ≤ 1 / 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let b := stdOrthonormalBasis ℝ E
  let i : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have cw : Continuous (wedge (b i) (b j) : Phase E → ℝ) := by unfold wedge; fun_prop
  refine ⟨{z | 0 < wedge (b i) (b j) z}, isOpen_lt continuous_const cw, fun l => ?_, ?_, ?_⟩
  · ext z
    obtain ⟨r, hr, h⟩ := orientation hg l z
    simp only [mem_preimage, mem_setOf_eq, h, mul_pos_iff_of_pos_left hr]
  · -- open and nonempty
    have := TextCleanFlow.openPos_unif (E := E)
    have hne : ({z : Phase E | 0 < wedge (b i) (b j) z}).Nonempty := by
      refine ⟨(b i, ⟨b j, by simp⟩), ?_⟩
      have h1 : ⟪b i, b i⟫ = 1 := by simp
      have h2 : ⟪b j, b j⟫ = 1 := by simp
      have h3 : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hij
      have h4 : ⟪b j, b i⟫ = 0 := b.orthonormal.2 hij.symm
      simp [wedge, h1, h2, h3, h4]
    have pos := (isOpen_lt continuous_const cw).measure_pos ((volume : Measure E).prod (unif E)) hne
    have ac : (volume : Measure E).prod (unif E) ≪ rho L := by
      unfold rho
      refine AbsolutelyContinuous.prod (withDensity_absolutelyContinuous' ?_ ?_) (AbsolutelyContinuous.refl _)
      · exact (hL.neg.rexp.measurable.ennreal_ofReal).aemeasurable
      · exact .of_forall fun x => by simpa using exp_pos _
    exact pos_iff_ne_zero.mpr fun h0 => pos.ne' (ac h0)
  · -- the flip maps the set to a disjoint set of the same probability
    have mA : MeasurableSet {z : Phase E | 0 < wedge (b i) (b j) z} := (isOpen_lt continuous_const cw).measurableSet
    have h1 := (flip_rho (L := L)).measure_preimage mA.nullMeasurableSet
    have hd : Disjoint {z : Phase E | 0 < wedge (b i) (b j) z} (flip ⁻¹' {z : Phase E | 0 < wedge (b i) (b j) z}) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      simp only [mem_setOf_eq, mem_preimage, wedge] at hz hz'
      rw [show (Sampler.flip z).1 = z.1 from rfl, show ((Sampler.flip z).2 : E) = -(z.2 : E) from rfl] at hz'
      simp only [inner_neg_left] at hz'
      linarith
    have h2 := measure_union hd (measurable_flip mA) (μ := rho L)
    have h3 : rho L ({z : Phase E | 0 < wedge (b i) (b j) z} ∪ flip ⁻¹' {z | 0 < wedge (b i) (b j) z}) ≤ 1 := prob_le_one
    rw [h2, h1, ← two_mul] at h3
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
    exact h3

/-- The exact score of `L(x) = g(|x|²)` is radial, so refreshes are necessary for ergodicity on such a target. -/
theorem refresh_needed {g g' : ℝ → ℝ} (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') {L : E → ℝ}
    (hL : ∀ x, L x = g (‖x‖ ^ 2)) (hD : 2 ≤ Module.finrank ℝ E) [IsProbabilityMeasure (rho L)] (c : ℝ) :
    (∀ (l : List Sub) (z : Phase E),
      (run (fun (_ : Unit) x => c • -(gradient L x)) (l.map fun m => (m, ())) z).1 ∈ Submodule.span ℝ {z.1, (z.2 : E)} ∧
      ((run (fun (_ : Unit) x => c • -(gradient L x)) (l.map fun m => (m, ())) z).2 : E) ∈
        Submodule.span ℝ {z.1, (z.2 : E)}) ∧
    ∃ A : Set (Phase E), IsOpen A ∧
      (∀ l : List Sub, run (fun (_ : Unit) x => c • -(gradient L x)) (l.map fun m => (m, ())) ⁻¹' A = A) ∧
      0 < rho L A ∧ rho L A ≤ 1 / 2 := by
  have hr : Radial (fun (_ : Unit) (x : E) => c • -(gradient L x)) := fun _ x =>
    ⟨c * -(2 * g' (‖x‖ ^ 2)), by
      change c • -(gradient L x) = _
      rw [FlowPaper.neg_grad dg hg' hL x, FlowRadial.rs]; module⟩
  have cL : Continuous L := by
    have : L = fun x => g (‖x‖ ^ 2) := funext hL
    rw [this]
    have cg : Continuous g := continuous_iff_continuousAt.mpr fun r => (dg r).continuousAt
    exact cg.comp (by fun_prop)
  refine ⟨fun l z => run_mem_span hr _ z, ?_⟩
  obtain ⟨A, h1, h2, h3⟩ := not_ergodic hr cL hD
  exact ⟨A, h1, fun l => h2 _, h3⟩

/-- Section 2.3: a ray of constant radius `r` on `N(0, I_D)` needs `r² = D - 1`, the balance of `1/r` and `c r`. -/
theorem circular_radius (hD : 2 ≤ Module.finrank ℝ E) {γ : ℝ → Phase E} (h : IsRay (fun x => (cod E : ℝ)⁻¹ • -x) γ) {r : ℝ}
    (hr : ∀ t, ‖(γ t).1‖ = r) : r ^ 2 = (Module.finrank ℝ E : ℝ) - 1 := by
  have hc : (cod E : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    unfold cod; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn : (0 : ℝ) < cod E := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
    rw [hc]; linarith
  have q0 : ∀ t, ⟪(γ t).1, ((γ t).2 : E)⟫ = 0 := by
    intro t
    have d := (h t).1.norm_sq
    have e : (fun t => ‖(γ t).1‖ ^ 2) = fun _ => r ^ 2 := by funext t; rw [hr]
    rw [e] at d
    have := d.unique (hasDerivAt_const t (r ^ 2))
    linarith
  have d := (h 0).1.inner ℝ (h 0).2
  have e : (fun t => ⟪(γ t).1, ((γ t).2 : E)⟫) = fun _ => 0 := funext q0
  rw [e] at d
  have h1 := d.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [real_inner_self_eq_norm_sq, norm_dir, tang, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq, hr, q0 0] at h1
  rw [← hc]
  field_simp at h1
  linarith

end measure

end RTS.TextCleanPlane
