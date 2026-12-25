import RTS.HighDim.Recurrence.LeastPeriod
import RTS.HighDim.Recurrence.RadialQuarticExample
import RTS.Dynamics.Flow.FlowStatements

/-!
# `res:recurrence` with the hypotheses of the paper

The profile of the target is given on `[0, ∞)`, with a derivative that is locally Lipschitz and nondecreasing there. The law, the
flow, the period and the harmonics use its values at `|x|² ≥ 0` only, so `FlowPaper.extend` reduces the statements to profiles
on the line. `part_i` collects (i) with the least period and the shares of the harmonics. `part_ii` collects (ii) with one
constant. `part_ii_quartic` is the radial quartic.
-/

open MeasureTheory Measure Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace Topology ENNReal

namespace RTS.LargePaper

open Sampler FlowFrequency FlowRadial GaussianStart LargePeriod LargeOrbit LargeShell LargeRecurrence LargeLeast LargeRadialLocal
  LargeFirst LargeSpread

/-! ### Only the values on `[0, ∞)` matter -/

section congr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g g' G G' : ℝ → ℝ}

theorem fl_congr (e' : ∀ r, 0 ≤ r → G' r = g' r) (c : ℝ) : (fl c g' : ℝ → Phase E → Phase E) = fl c G' := by
  have : (fun x : E => c • rs g' x) = fun x => c • rs G' x := by
    funext x; rw [rs, rs, e' _ (sq_nonneg _)]
  funext t z; rw [fl, fl, this]

theorem fE_congr (e' : ∀ r, 0 ≤ r → G' r = g' r) : fE E g' = fE E G' := fl_congr e' _

theorem period_congr (e' : ∀ r, 0 ≤ r → G' r = g' r) (c : ℝ) : (period c g' : Phase E → ℝ) = period c G' := by
  have : (pers c g' : Phase E → Set ℝ) = pers c G' := by funext z; unfold pers; rw [fl_congr e' c]
  funext z; unfold period; rw [this]

theorem TR_congr (e' : ∀ r, 0 ≤ r → G' r = g' r) : (TR g' : Phase E → ℝ) = TR G' := by
  funext z; unfold TR; rw [period_congr e']

theorem vR_congr (e' : ∀ r, 0 ≤ r → G' r = g' r) : (vR g' : ℕ → Phase E → ℝ) = vR G' := by
  funext n z; unfold vR; rw [period_congr e', fE_congr e']

variable [MeasurableSpace E] [BorelSpace E]

theorem rL_congr (e : ∀ r, 0 ≤ r → G r = g r) : rL E g = rL E G := by
  have : (fun x : E => g (‖x‖ ^ 2)) = fun x => G (‖x‖ ^ 2) := funext fun x => (e _ (sq_nonneg _)).symm
  change rho _ = rho _; rw [this]

theorem corrR_congr (e : ∀ r, 0 ≤ r → G r = g r) (e' : ∀ r, 0 ≤ r → G' r = g' r) (S : ℝ) :
    corrR E g g' S = corrR E G G' S := by
  unfold corrR; rw [rL_congr e, fE_congr e']

theorem disp2_congr (e : ∀ r, 0 ≤ r → G r = g r) (e' : ∀ r, 0 ≤ r → G' r = g' r) (S : ℝ) :
    disp2 E g g' S = disp2 E G G' S := by
  unfold disp2; rw [rL_congr e, TR_congr e', vR_congr e']

theorem disp4_congr (e : ∀ r, 0 ≤ r → G r = g r) (e' : ∀ r, 0 ≤ r → G' r = g' r) (S : ℝ) :
    disp4 E g g' S = disp4 E G G' S := by
  unfold disp4; rw [rL_congr e, TR_congr e', vR_congr e']

/-! ### Part (i) -/

/-- **`res:recurrence`(i).** Let `L(x) = g(|x|²)` have the normalised density `e^{-L}` in dimension `D ≥ 2`, where `g'` is locally
Lipschitz and nondecreasing on `[0, ∞)` and positive at some point. Then `0 < Var R < ∞`, almost every ray has a motion of
`(R, q)` with the least period `T = TR g'`, the shares `f_n` of the harmonics add up to `1 - Var (orbit mean of R)/Var R`, and
for every arc `S` the deficit `1 - C_R(S)` is the sum over the harmonics and satisfies the two inequalities. -/
theorem part_i (dg : ∀ r, 0 ≤ r → HasDerivWithinAt g (g' r) (Ici 0) r) (lg : LocallyLipschitzOn (Ici 0) g')
    (hm : MonotoneOn g' (Ici 0)) {r₁ : ℝ} (h1 : 0 ≤ r₁) (hr₁ : 0 < g' r₁) (hD : 2 ≤ Module.finrank ℝ E)
    [IsProbabilityMeasure (rL E g)] :
    MemLp rr 2 (rL E g) ∧ 0 < Var[rr; rL E g] ∧
    (∀ᵐ z ∂rL E g, IsLeast {L : ℝ | 0 < L ∧ ∀ t, Rq (fE E g' (t + L) z) = Rq (fE E g' t z)} (TR g' z)) ∧
    HasSum (fun n : ℕ => (∫ z, vR g' (n + 1) z ∂rL E g) / Var[rr; rL E g])
      (1 - Var[om (fE E g') rr (TR g'); rL E g] / Var[rr; rL E g]) ∧
    ∀ S, HasSum (fun n : ℕ => (∫ z, vR g' (n + 1) z * (1 - cos (2 * π * (n + 1) * (S / TR g' z))) ∂rL E g) / Var[rr; rL E g])
        (1 - corrR E g g' S) ∧
      ENNReal.ofReal (1 - corrR E g g' S) ≤ disp2 E g g' S ∧
      disp2 E g g' S ≤ ENNReal.ofReal (1 - corrR E g g' S) + disp4 E g g' S := by
  obtain ⟨G, G', dG, lG, eG⟩ := FlowPaper.extend dg lg
  have e : ∀ r, 0 ≤ r → G r = g r := fun r hr => (eG r hr).1
  have e' : ∀ r, 0 ≤ r → G' r = g' r := fun r hr => (eG r hr).2
  have mG : MonotoneOn G' (Ici 0) := fun a ha b hb hab => by rw [e' a ha, e' b hb]; exact hm ha hb hab
  have pG : 0 < G' r₁ := by rw [e' r₁ h1]; exact hr₁
  have pr : IsProbabilityMeasure (rL E G) := by rw [← rL_congr e]; infer_instance
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun t => (dG t).continuousAt
  have hf : MemLp rr 2 (rL E G) := by
    refine LargeTilt.memLp_sq (σ := √(1 / (2 * G' r₁))) (κ := G r₁ - G' r₁ * r₁) (sqrt_pos.mpr (by positivity)) cG fun r hr => ?_
    have := tangent_le dG mG h1 hr
    have e : r / (2 * √(1 / (2 * G' r₁)) ^ 2) = G' r₁ * r := by rw [sq_sqrt (by positivity)]; field_simp
    rw [e]; linarith
  obtain ⟨-, -, -, -, v0, h⟩ := LargeRecurrence.recurrence (E := E) dG lG hD mG h1 pG
  simp only [corrR_congr e e', disp2_congr e e', disp4_congr e e', rL_congr (E := E) e, TR_congr (E := E) e', vR_congr (E := E) e',
    fE_congr (E := E) e']
  exact ⟨hf, v0, least dG lG hD mG h1 pG, radial_shares dG lG hD mG h1 pG, fun S => ⟨(h S).1, (h S).2.1, (h S).2.2.1⟩⟩

end congr

/-! ### Part (ii) -/

/-- The profile of the target on `[0, ∞)`. -/
structure Half (γ γ' : ℝ → ℝ) (ρ₀ : ℝ) : Prop where
  d : ∀ r, 0 ≤ r → HasDerivWithinAt γ (γ' r) (Ici 0) r
  lip : LocallyLipschitzOn (Ici 0) γ'
  mono : MonotoneOn γ' (Ici 0)
  pos : 0 < ρ₀
  crit : 2 * ρ₀ * γ' ρ₀ = 1

variable {γ γ' : ℝ → ℝ} {ρ₀ : ℝ}

theorem of_shell (h : Shell γ γ' ρ₀) : Half γ γ' ρ₀ :=
  ⟨fun r _ => (h.d r).hasDerivWithinAt, h.lip.locallyLipschitzOn, h.mono, h.pos, h.crit⟩

theorem Half.shell (h : Half γ γ' ρ₀) : ∃ G G' : ℝ → ℝ, Shell G G' ρ₀ ∧ ∀ r, 0 ≤ r → G r = γ r ∧ G' r = γ' r := by
  obtain ⟨G, G', dG, lG, eG⟩ := FlowPaper.extend h.d h.lip
  refine ⟨G, G', ⟨dG, lG, fun a ha b hb hab => ?_, h.pos, ?_⟩, eG⟩
  · rw [(eG a ha).2, (eG b hb).2]; exact h.mono ha hb hab
  · rw [(eG ρ₀ h.pos.le).2]; exact h.crit

/-- **`res:recurrence`(ii).** Let `γ'` be locally Lipschitz and nondecreasing on `[0, ∞)`, `2 r₀ γ'(r₀) = 1`, `γ'` three times
continuously differentiable near `r₀ > 0`, and `w² = 4 (γ'(r₀) + r₀ γ''(r₀))`. There are `C` and `D₀` such that for every `D ≥ 2`
the target `L(x) = D γ(|x|²/D) + c` can be normalised, and on it

* `|C_R(√D θ) - cos wθ| ≤ C/√D` for `0 ≤ θ ≤ 3π/w`;
* the maximum of `C_R(√D θ)` over `[π/w, 3π/w]` is attained, and every maximiser satisfies `(θ - 2π/w)² ≤ C/√D` and
  `0 ≤ 1 - C_R(√D θ) ≤ C/D²`;
* for `D ≥ D₀`, `1 - C_R(√D θ) ≤ 2π² Σ n² f_n CV_n² ≤ C/D²` at every maximiser, with the sum taken at the arc `√D 2π/w`. -/
theorem part_ii (h : Half γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) : ∃ C > 0, ∃ D₀ : ℕ, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → (∃ c, IsProbabilityMeasure (rD E γ c)) ∧ ∀ c, IsProbabilityMeasure (rD E γ c) →
        (∀ θ ∈ Icc 0 (3 * π / ww γ' ρ₀), |CR E γ γ' c θ - cos (ww γ' ρ₀ * θ)| ≤ C / √(Module.finrank ℝ E)) ∧
        (∃ θ ∈ Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀), IsMaxOn (CR E γ γ' c) (Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀)) θ) ∧
        ∀ θ ∈ Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀), IsMaxOn (CR E γ γ' c) (Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀)) θ →
          (θ - 2 * π / ww γ' ρ₀) ^ 2 ≤ C / √(Module.finrank ℝ E) ∧ 0 ≤ 1 - CR E γ γ' c θ ∧
          1 - CR E γ γ' c θ ≤ C / (Module.finrank ℝ E : ℝ) ^ 2 ∧
          (D₀ ≤ Module.finrank ℝ E →
            ENNReal.ofReal (1 - CR E γ γ' c θ) ≤ disp2 E (gD γ (Module.finrank ℝ E) c) (gD' γ' (Module.finrank ℝ E))
              (√(Module.finrank ℝ E) * (2 * π / ww γ' ρ₀)) ∧
            disp2 E (gD γ (Module.finrank ℝ E) c) (gD' γ' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * (2 * π / ww γ' ρ₀)) ≤
              ENNReal.ofReal (C / (Module.finrank ℝ E : ℝ) ^ 2)) := by
  obtain ⟨G, G', hG, eG⟩ := h.shell
  have ev : γ' =ᶠ[𝓝 ρ₀] G' := by
    filter_upwards [eventually_gt_nhds h.pos] with r hr using (eG r hr.le).2.symm
  have hc' : ContDiffAt ℝ 3 G' ρ₀ := hc.congr_of_eventuallyEq ev.symm
  have ew : ww γ' ρ₀ = ww G' ρ₀ := by unfold ww; rw [ev.deriv_eq, ev.eq_of_nhds]
  obtain ⟨C₁, p₁, H₁⟩ := first_recurrence hG hc'
  obtain ⟨C₂, p₂, D₀, H₂⟩ := deficit hG hc'
  have l₁ := le_max_left C₁ C₂
  have l₂ := le_max_right C₁ C₂
  refine ⟨max C₁ C₂, lt_max_of_lt_left p₁, D₀, ?_⟩
  intro E _ _ _ _ _ hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have e : ∀ c r, 0 ≤ r → gD G (Module.finrank ℝ E) c r = gD γ (Module.finrank ℝ E) c r := fun c r hr => by
    rw [gD, gD, (eG _ (div_nonneg hr D0.le)).1]
  have e' : ∀ r, 0 ≤ r → gD' G' (Module.finrank ℝ E) r = gD' γ' (Module.finrank ℝ E) r := fun r hr => by
    rw [gD', gD', (eG _ (div_nonneg hr D0.le)).2]
  have eL : ∀ c, rD E γ c = rD E G c := fun c => rL_congr (e c)
  have eC : ∀ c, CR E γ γ' c = CR E G G' c := fun c => by funext θ; unfold CR; exact corrR_congr (e c) e' _
  refine ⟨?_, fun c pc => ?_⟩
  · obtain ⟨c, hc⟩ := LargeQuartic.exists_const hG E hD
    exact ⟨c, by rw [eL c]; exact hc⟩
  have pc' : IsProbabilityMeasure (rD E G c) := by rw [← eL c]; exact pc
  obtain ⟨a₁, a₂, a₃⟩ := H₁ E hD c pc'
  rw [eC c, ew, disp2_congr (e c) e']
  have s0 : 0 ≤ √(Module.finrank ℝ E : ℝ) := sqrt_nonneg _
  refine ⟨fun θ hθ => (a₁ θ hθ).trans (by gcongr), a₂, fun θ hθ m => ?_⟩
  obtain ⟨b₁, b₂, b₃⟩ := a₃ θ hθ m
  refine ⟨b₁.trans (by gcongr), b₂, b₃.trans (by gcongr), fun h0 => ?_⟩
  obtain ⟨d₁, d₂⟩ := H₂ E hD h0 c pc' θ hθ m
  exact ⟨d₁, d₂.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩

/-- The hypotheses of `part_ii` hold for the radial quartic `γ(r) = r/2 + r²/4`, with `r₀ = (√5 - 1)/2` and `w² = 2√5`. -/
theorem quartic_half : Half LargeQuartic.q4 LargeQuartic.q4' ((√5 - 1) / 2) ∧ ContDiffAt ℝ 3 LargeQuartic.q4' ((√5 - 1) / 2) ∧
    ww LargeQuartic.q4' ((√5 - 1) / 2) = √(2 * √5) := by
  refine ⟨of_shell LargeQuartic.quartic, ?_, LargeQuartic.quartic_w⟩
  have : LargeQuartic.q4' = fun r : ℝ => 1 / 2 + r / 2 := by funext r; rw [LargeQuartic.q4']
  rw [this]; fun_prop

end RTS.LargePaper
