import RTS.Bias.RadialTargets.BiasPotential

/-!
# The leading bias of the chain without noise (paper: `thm:gauss-clean`, `prop:gc-source`)

`clean_bias`: for a target of the class `Tame`, a palindromic scheme with the energy bound `StepBound`, and discrete chains that are geometrically
ergodic with uniform constants, the stationary law of the chain with `K` steps of size `h = S/K` satisfies
`μ_h f = π f + h² ∫ a f dπ + o(h²)`, uniformly over all measurable `f` with `|f| ≤ e^{λ|x|}`. Here `a = ∑ Pⁿ q`, `q(x) = E_u [φ(z_S) - φ(z_0)]`, and `P` is
the chain with exact trajectories.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasClean

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasErgodic BiasPot

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- A coordinate that is not used can be dropped. -/
theorem drop {X Θ Ω : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Ω] {pr : Measure X} [SFinite pr] {ν : Measure Θ} [SFinite ν]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {H : X × Θ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H (p.1, p.2.1) ∂(pr.prod (ν.prod Q)) = ∫⁻ p, H p ∂(pr.prod ν) :=
  ((MeasurePreserving.id pr).prod (measurePreserving_fst (μ := ν) (ν := Q))).lintegral_comp hH

/-- `Rev` for a map that does not use a part of the randomness. -/
theorem Rev.drop {X Θ Ω : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Ω] {pr : Measure X} [SFinite pr] {ν : Measure Θ} [SFinite ν]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : X × (Θ × Ω) → X} {W : X × (Θ × Ω) → ℝ} (h : Rev pr (ν.prod Q) F W) {F' : X × Θ → X} {W' : X × Θ → ℝ}
    (mF : Measurable F') (mW : Measurable W') (hF : ∀ p, F p = F' (p.1, p.2.1)) (hW : ∀ p, W p = W' (p.1, p.2.1)) : Rev pr ν F' W' := by
  refine ⟨mF, mW, fun G mG => ?_⟩
  have s := h.sym G mG
  simp only [hF, hW] at s
  have m1 : Measurable fun p : X × Θ => G (p.1, F' p) * ENNReal.ofReal (exp (-W' p)) := (mG.comp (measurable_fst.prodMk mF)).mul mW.neg.exp.ennreal_ofReal
  have m2 : Measurable fun p : X × Θ => G (F' p, p.1) := mG.comp (mF.prodMk measurable_fst)
  rw [← BiasClean.drop (Q := Q) m1, ← BiasClean.drop (Q := Q) m2]
  exact s

variable [Nontrivial E]

/-- The discrete trajectories without noise are reversible with respect to the target, with the energy error as the density. -/
theorem rev_clean (h : Tame L m b M Γ γ) {l : List Sub} (hl : l.reverse = l) (S : ℝ) (K : ℕ) : Rev (pos L) (unif E) (cF L l S K) (werr L l S K) := by
  haveI := h.prob
  have mL : Measurable L := h.smooth.continuous.measurable
  have mg : Measurable fun p : E × Unit => (fun _ : Unit => fld (scr L)) p.2 p.1 := (fld_lip h).continuous.measurable.comp measurable_fst
  have hQ : MeasurePreserving (fun ω : Fin K → Unit => ω ∘ Fin.rev) (Measure.dirac fun _ => ()) (Measure.dirac fun _ => ()) := by
    have : (fun ω : Fin K → Unit => ω ∘ Fin.rev) = id := funext fun ω => Subsingleton.elim _ _
    rw [this]; exact MeasurePreserving.id _
  have R := rev_run (B := Unit) (g := fun _ : Unit => fld (scr L)) mL mg (BiasRun.scale_rev hl (S / K)) K hQ
  obtain ⟨m1, m2⟩ := meas_wend h l S K
  refine Rev.drop R (measurable_fst.comp m1) m2 (fun p => ?_) fun p => ?_
  · change (run (fun _ : Unit => fld (scr L)) (moves (l.map (scale (S / K))) p.2.2) (p.1, p.2.1)).1 = _
    rw [run_same (fun _ => rfl)]; rfl
  · have : p.2.2 = fun _ => () := Subsingleton.elim _ _
    change energy L (fun _ : Unit => fld (scr L)) (moves (l.map (scale (S / K))) p.2.2) (p.1, p.2.1) = _
    rw [this]; rfl

theorem path_clean (h : Tame L m b M Γ γ) (l : List Sub) {S : ℝ} (S0 : 0 ≤ S) (K : ℕ) (p : E × Dir E) : ‖cF L l S K p‖ ≤ ‖p.1‖ + S * darc l := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · change ‖p.1‖ ≤ _; have := mul_nonneg S0 (darc_nonneg l); linarith
  · exact h.move l S0 hK p le_rfl

/-- The leading bias of the stationary law, uniformly over all test functions with the weight. -/
theorem clean_bias (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hb : StepBound L l) (hl : l.reverse = l) (hd : dsum l = 1)
    (hk : ksum l = 1) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) {q₀ K₁ C ρ M' : ℝ} (D : Drift (Pk L S) (wt lam) q₀ K₁)
    (Er : Erg (Pk L S) (wt lam) C ρ M' (pos L)) {q₁ K₂ C₁ ρ₁ M₁ : ℝ} {μ : ℕ → Measure E}
    (hdr : ∀ᶠ K : ℕ in atTop, Drift (ker (unif E) (cF L l S K)) (wt lam) q₁ K₂)
    (herg : ∀ᶠ K : ℕ in atTop, Erg (ker (unif E) (cF L l S K)) (wt lam) C₁ ρ₁ M₁ (μ K)) :
    ∃ a : E → ℝ, Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ (∀ x, a x - ∫ y, a y ∂Pk L S x = src L l S x) ∧ ∫ x, a x ∂pos L = 0 ∧
      (∀ x, HasSum (fun n => ∫ y, src L l S y ∂(Pk L S ^ n) x) (a x)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI := h.prob
  haveI := markov_Pk h S
  obtain ⟨A, A0, hA⟩ := src_growth h l S0.le l0
  obtain ⟨a, ca, ba, ea, a0, hs⟩ := potential h D Er (src_cont h l S) A0 hA (src_mean h hD l S)
  refine ⟨a, ca, ⟨_, ba⟩, ea, a0, hs, fun ε ε0 => ?_⟩
  have F : Fam (pos L) (fun _ : ℕ => unif E) (fun K => cF L l S K) (fun K => werr L l S K) (S * darc l) :=
    ⟨fun _ => inferInstance, fun K => rev_clean h hl S K, fun K p => path_clean h l S0.le K p⟩
  obtain ⟨A₁, B₁, A1, B1, h1⟩ := dens_bound h hD hb S0
  obtain ⟨A₂, B₂, A2, B2, h2⟩ := adj_bound h hD hb S0 (a := a) l0.le ba
  have ePa : ∀ x, ∫ y, a y ∂Pk L S x = ∫ u, a (fl L S (x, u)).1 ∂unif E := int_Pk h S ca.measurable
  have C0 : 0 ≤ A * (C / (1 - ρ)) := by
    have := (abs_nonneg _).trans (ba 0)
    exact nonneg_of_mul_nonneg_left this (wt_pos _ _)
  have bPa : ∀ x, |∫ y, a y ∂Pk L S x| ≤ (A * (C / (1 - ρ)) + A) * wt lam x := fun x => by
    have e1 : ∫ y, a y ∂Pk L S x = a x - src L l S x := by have := ea x; linarith
    rw [e1, add_mul]; exact (abs_sub _ _).trans (add_le_add (ba x) (hA x))
  refine main (fun C => h.expint C) l0.le F (P := Pk L S) hdr herg (κ := fun K => (S / K) ^ 2) ?_ (a := fun _ => a) (q := fun _ => src L l S)
    (fun _ => ca.measurable) (fun _ => (src_cont h l S).measurable) (fun _ => ba) (fun _ => ea) (fun _ => a0) (fun x => ?_) (A₁ := A₁ + A)
    (B₁ := B₁ + lam) ?_ (fun x => ?_) (A₂ := A₂ + (A * (C / (1 - ρ)) + A)) (B₂ := B₂ + lam) ?_ ε0
  · filter_upwards [eventually_gt_atTop 0] with K hK
    have : (0 : ℝ) < K := by exact_mod_cast hK
    positivity
  · have := (dens_tendsto h hD hb hl hd hk S0 x).sub_const (src L l S x)
    rwa [sub_self] at this
  · filter_upwards [h1] with K hK x
    have e1 : exp (B₁ * ‖x‖) ≤ exp ((B₁ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
    have e2 : wt lam x ≤ exp ((B₁ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B1 (norm_nonneg x)])
    refine (abs_sub _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((hK x).trans (mul_le_mul_of_nonneg_left e1 A1)) ((hA x).trans (mul_le_mul_of_nonneg_left e2 A0.le))
  · have := (adj_tendsto h hD hb hd hk S0 ca l0.le ba x).sub_const (∫ y, a y ∂Pk L S x)
    rw [ePa x, sub_self] at this
    simpa only [ePa x] using this
  · filter_upwards [h2] with K hK x
    have e1 : exp (B₂ * ‖x‖) ≤ exp ((B₂ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
    have e2 : wt lam x ≤ exp ((B₂ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B2 (norm_nonneg x)])
    refine (abs_sub _ _).trans ?_
    rw [add_mul]
    exact add_le_add ((hK x).trans (mul_le_mul_of_nonneg_left e1 A2)) ((bPa x).trans (mul_le_mul_of_nonneg_left e2 (by positivity)))

end RTS.BiasClean
