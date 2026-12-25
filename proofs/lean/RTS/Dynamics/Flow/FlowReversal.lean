import RTS.Dynamics.Flow.KickFieldDivergence

/-!
# Reversal of the flow (paper: `lem:VarW-reversal`)
-/

open MeasureTheory ProbabilityTheory

namespace RTS.FlowReversal

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A global solution of `eq:flow`: `x' = u`, `u' = c P_u s(x)`. -/
def IsSol (c : ℝ) (s : E → E) (z : ℝ → E × E) : Prop :=
  ∀ t, HasDerivAt (fun t => (z t).1) (z t).2 t ∧
    HasDerivAt (fun t => (z t).2) (c • kickField (s (z t).1) (z t).2) t

/-- The velocity flip. -/
def flip (z : E × E) : E × E := (z.1, -z.2)

theorem kickField_neg (w u : E) : kickField w (-u) = kickField w u := by
  simp [kickField]

/-- Flipping and running time backwards from `S` maps solutions to solutions. -/
theorem IsSol.reverse {c : ℝ} {s : E → E} {z : ℝ → E × E} (h : IsSol c s z) (S : ℝ) :
    IsSol c s fun t => flip (z (S - t)) := by
  intro t
  have hS : HasDerivAt (fun t : ℝ => S - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub S
  constructor
  · simpa [flip, Function.comp_def] using (h (S - t)).1.scomp t hS
  · have := ((h (S - t)).2.scomp t hS).neg
    simpa [flip, kickField_neg, Function.comp_def, Pi.neg_def] using this

/-- If solutions exist and are unique, `T = R φ_S` satisfies `φ_S T = R`. -/
theorem flow_flip_flow {c : ℝ} {s : E → E} {φ : ℝ → E × E → E × E} (h0 : ∀ z, φ 0 z = z)
    (hsol : ∀ z, IsSol c s fun t => φ t z)
    (huniq : ∀ z, IsSol c s z → ∀ t, z t = φ t (z 0)) (S : ℝ) (z : E × E) :
    φ S (flip (φ S z)) = flip z := by
  have := huniq _ ((hsol z).reverse S) S
  simpa [h0] using this.symm

end Flow

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {R φ : Z → Z} {m : Z → ℝ}

/-- `lem:VarW-reversal`: `(m(z₀), m(φ z₀))` is exchangeable. -/
theorem exchangeable (hR : MeasurePreserving R ρ ρ) (hφ : MeasurePreserving φ ρ ρ)
    (hrev : ∀ z, φ (R (φ z)) = R z) (hm : Measurable m) (hmR : ∀ z, m (R z) = m z) :
    ρ.map (fun z => (m z, m (φ z))) = ρ.map fun z => (m (φ z), m z) := by
  have hT : MeasurePreserving (R ∘ φ) ρ ρ := hR.comp hφ
  have h1 : Measurable fun z => (m z, m (φ z)) := hm.prodMk (hm.comp hφ.measurable)
  conv_lhs => rw [← hT.map_eq]
  rw [Measure.map_map h1 hT.measurable]
  congr 1
  funext z
  simp [hrev, hmR]

/-- `lem:VarW-reversal`: every odd function of `Δm` has mean zero, in particular `Δm` and
`(Δm)³`. -/
theorem integral_odd (hR : MeasurePreserving R ρ ρ) (hφ : MeasurePreserving φ ρ ρ)
    (hrev : ∀ z, φ (R (φ z)) = R z) (hm : Measurable m) (hmR : ∀ z, m (R z) = m z) {g : ℝ → ℝ}
    (hg : Measurable g) (hodd : ∀ x, g (-x) = -g x) : ∫ z, g (m (φ z) - m z) ∂ρ = 0 := by
  have hmφ : Measurable fun z => m (φ z) := hm.comp hφ.measurable
  have hG : Measurable fun p : ℝ × ℝ => g (p.2 - p.1) := by fun_prop
  have h1 : ∫ z, g (m (φ z) - m z) ∂ρ = ∫ z, g (m z - m (φ z)) ∂ρ := by
    have e := congrArg (fun ν => ∫ p, g (p.2 - p.1) ∂ν) (exchangeable hR hφ hrev hm hmR)
    rwa [integral_map (hm.prodMk hmφ).aemeasurable hG.aestronglyMeasurable,
      integral_map (hmφ.prodMk hm).aemeasurable hG.aestronglyMeasurable] at e
  have h2 : ∫ z, g (m z - m (φ z)) ∂ρ = -∫ z, g (m (φ z) - m z) ∂ρ := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [← hodd, neg_sub]
  linarith

theorem mean_and_cube (hR : MeasurePreserving R ρ ρ) (hφ : MeasurePreserving φ ρ ρ)
    (hrev : ∀ z, φ (R (φ z)) = R z) (hm : Measurable m) (hmR : ∀ z, m (R z) = m z) :
    ∫ z, (m (φ z) - m z) ∂ρ = 0 ∧ ∫ z, (m (φ z) - m z) ^ 3 ∂ρ = 0 :=
  ⟨integral_odd hR hφ hrev hm hmR (g := fun x => x) measurable_id fun _ => rfl,
    integral_odd hR hφ hrev hm hmR (g := fun x => x ^ 3) (by fun_prop) fun x => by ring⟩

/-- `lem:VarW-reversal`: `E (Δm)² = 2 Var(m) (1 - r)` with `r` the autocorrelation. For
`m ∼ χ²_{D-1}` the variance is `2 (D - 1)`, which gives `4 (D - 1) (1 - r)`. -/
theorem second_moment [IsProbabilityMeasure ρ] (hφ : MeasurePreserving φ ρ ρ) (hm : Measurable m)
    (hm2 : MemLp m 2 ρ) {r : ℝ} (hr : cov[fun z => m (φ z), m; ρ] = r * Var[m; ρ]) :
    ∫ z, (m (φ z) - m z) ^ 2 ∂ρ = 2 * Var[m; ρ] * (1 - r) := by
  have hmφ : MemLp (fun z => m (φ z)) 2 ρ := hm2.comp_measurePreserving hφ
  have hv : Var[fun z => m (φ z); ρ] = Var[m; ρ] := by
    have := variance_map (X := m) (Y := φ) (μ := ρ) (by rw [hφ.map_eq]; exact hm.aemeasurable)
      hφ.measurable.aemeasurable
    rw [hφ.map_eq] at this
    exact this.symm
  have hmean : ∫ z, m (φ z) ∂ρ = ∫ z, m z ∂ρ := by
    have := integral_map (μ := ρ) hφ.measurable.aemeasurable (f := m) hm.aestronglyMeasurable
    rw [hφ.map_eq] at this
    exact this.symm
  have h0 : ∫ z, (m (φ z) - m z) ∂ρ = 0 := by
    rw [integral_sub (hmφ.integrable one_le_two) (hm2.integrable one_le_two), hmean, sub_self]
  have h1 := variance_sub hmφ hm2
  rw [variance_eq_integral (hmφ.sub hm2).aestronglyMeasurable.aemeasurable] at h1
  simp only [Pi.sub_apply, h0, sub_zero, hv, hr] at h1
  rw [h1]; ring

end RTS.FlowReversal
