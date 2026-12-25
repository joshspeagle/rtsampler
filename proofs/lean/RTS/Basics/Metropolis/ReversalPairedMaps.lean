import RTS.Basics.Metropolis.EnergyErrorSymmetry

/-!
# Exactness with random batches (paper: `thm:exactness`)

`Ψ ω` is the trajectory map with batch randomness `ω`, `R` the flip, `ι` the reversal of the
batches. The structure `Paired` collects (M), (Pair) and (N).
-/

open MeasureTheory Real
open scoped ENNReal

namespace RTS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

/-- Detailed balance for a function of both ends of the move. -/
theorem lintegral_acc_pair (h : FlipSymmetric P F W) {G : Ω × Ω → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, acc W z * G (z, F z) ∂P = ∫⁻ z, acc W z * G (F z, z) ∂P := by
  have hm : Measurable fun z => acc W z * G (z, F z) :=
    (measurable_acc h.measW).mul (hG.comp (measurable_id.prodMk h.measF))
  rw [← h.cov _ hm]
  refine lintegral_congr fun z => ?_
  have : acc W z = acc W (F z) * ENNReal.ofReal (exp (-W z)) := by
    unfold acc
    have e1 : ENNReal.ofReal (exp (W z)) * ENNReal.ofReal (exp (-W z)) = 1 := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; simp
    rw [h.odd, neg_neg, min_mul, one_mul, e1, min_comm]
  rw [this, h.invol]; ring

variable {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B]

/-- Conditions (M), (Pair) and (N) of `thm:exactness`, with the energy error `W ω`. -/
structure Paired (ρ : Measure Z) (Ξ : Measure B) (Ψ : B → Z → Z) (R : Z → Z) (ι : B → B)
    (W : B → Z → ℝ) : Prop where
  measΨ : Measurable fun p : Z × B => Ψ p.2 p.1
  measW : Measurable fun p : Z × B => W p.2 p.1
  flip : ∀ z, R (R z) = z
  flipρ : MeasurePreserving R ρ ρ
  ι_invol : ∀ ω, ι (ι ω) = ω
  ιΞ : MeasurePreserving ι Ξ Ξ
  pair : ∀ ω z, Ψ (ι ω) (R (Ψ ω z)) = R z
  odd : ∀ ω z, W (ι ω) (R (Ψ ω z)) = -W ω z
  cov : ∀ ω, ∀ f : Z → ℝ≥0∞, Measurable f →
    ∫⁻ z, f (Ψ ω z) * ENNReal.ofReal (exp (-W ω z)) ∂ρ = ∫⁻ z, f z ∂ρ

variable {ρ : Measure Z} {Ξ : Measure B} [IsProbabilityMeasure ρ] [IsProbabilityMeasure Ξ]
  {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B} {V : B → Z → ℝ}

/-- `(z, ω) ↦ (R Ψ_ω z, ι ω)` is an involution of the extended space to which the results of
`Involution` apply. -/
theorem Paired.flipSymmetric (h : Paired ρ Ξ Ψ R ι V) :
    FlipSymmetric (ρ.prod Ξ) (fun p => (R (Ψ p.2 p.1), ι p.2)) (fun p => V p.2 p.1) where
  measF := (h.flipρ.measurable.comp h.measΨ).prodMk (h.ιΞ.measurable.comp measurable_snd)
  measW := h.measW
  invol p := by simp [h.pair, h.flip, h.ι_invol]
  odd p := h.odd _ _
  cov f hf := by
    have hF : Measurable fun p : Z × B => (R (Ψ p.2 p.1), ι p.2) :=
      (h.flipρ.measurable.comp h.measΨ).prodMk (h.ιΞ.measurable.comp measurable_snd)
    have hL : Measurable fun p : Z × B => f (R (Ψ p.2 p.1), ι p.2) *
        ENNReal.ofReal (exp (-V p.2 p.1)) :=
      (hf.comp hF).mul (measurable_exp.comp h.measW.neg).ennreal_ofReal
    rw [lintegral_prod_symm' _ hL, lintegral_prod_symm' _ hf]
    have h1 : ∀ ω, ∫⁻ z, f (R (Ψ ω z), ι ω) * ENNReal.ofReal (exp (-V ω z)) ∂ρ =
        ∫⁻ z, f (z, ι ω) ∂ρ := by
      intro ω
      have hs : Measurable fun z => f (z, ι ω) := hf.comp (measurable_id.prodMk measurable_const)
      rw [h.cov ω (fun z => f (R z, ι ω)) (hs.comp h.flipρ.measurable)]
      exact h.flipρ.lintegral_comp hs
    simp only [h1]
    exact h.ιΞ.lintegral_comp (f := fun ω => ∫⁻ z, f (z, ω) ∂ρ) hf.lintegral_prod_left'

/-- `thm:exactness`(i): the adjusted kernel with fresh random batches preserves `ρ`. -/
theorem batch_chain_invariant (h : Paired ρ Ξ Ψ R ι V) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, (acc (fun p : Z × B => V p.2 p.1) p * g (Ψ p.2 p.1) +
      (1 - acc (fun p : Z × B => V p.2 p.1) p) * g (R p.1)) ∂(ρ.prod Ξ) = ∫⁻ z, g z ∂ρ := by
  have hR : MeasurePreserving (Prod.map R id) (ρ.prod Ξ) (ρ.prod Ξ) :=
    h.flipρ.prod (MeasurePreserving.id Ξ)
  have := adjusted_chain_invariant h.flipSymmetric hR (g := fun p => g p.1) (hg.comp measurable_fst)
  simp only [Prod.map, h.flip] at this
  have hg1 : Measurable fun p : Z × B => g p.1 := hg.comp measurable_fst
  rw [this, lintegral_prod _ hg1.aemeasurable]
  simp

/-- `thm:exactness`(i): `ρ(dz) P(z, dz') = ρ(dz') P(R z', d(R z))`, tested on `H(z, z')`. -/
theorem batch_chain_skew (h : Paired ρ Ξ Ψ R ι V) {H : Z × Z → ℝ≥0∞} (hH : Measurable H) :
    let a := acc (fun p : Z × B => V p.2 p.1)
    ∫⁻ p, (a p * H (p.1, Ψ p.2 p.1) + (1 - a p) * H (p.1, R p.1)) ∂(ρ.prod Ξ) =
      ∫⁻ p, (a p * H (R (Ψ p.2 p.1), R p.1) + (1 - a p) * H (R (R p.1), R p.1)) ∂(ρ.prod Ξ) := by
  intro a
  have ha : Measurable a := measurable_acc h.measW
  have hR := h.flipρ.measurable
  have m1 : Measurable fun p : Z × B => a p * H (p.1, Ψ p.2 p.1) :=
    ha.mul (hH.comp (measurable_fst.prodMk h.measΨ))
  have m2 : Measurable fun p : Z × B => a p * H (R (Ψ p.2 p.1), R p.1) :=
    ha.mul (hH.comp ((hR.comp h.measΨ).prodMk (hR.comp measurable_fst)))
  rw [lintegral_add_left m1, lintegral_add_left m2]
  simp only [h.flip]
  congr 1
  have := lintegral_acc_pair h.flipSymmetric
    (G := fun q : (Z × B) × (Z × B) => H (q.1.1, R q.2.1))
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk
      (hR.comp (measurable_fst.comp measurable_snd))))
  simpa only [h.flip] using this

end RTS
