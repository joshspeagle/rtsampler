import RTS.Accuracy.Epochs.EpochSecondOrder
import RTS.Accuracy.Epochs.EpochStationaryLaw
import RTS.Accuracy.Epochs.BiasFirstTwoOrders
import RTS.Accuracy.BiasSize.NoiseTermGradient

/-!
# The bias of an epoch (paper: `thm:epochs`)

`half_gap` is the mean of the second-order coefficient of a random word under the reference law. `EpoBias.bias_with` puts it into
`EpoFirst.second`: the stationary mean of a function `f(x)` is `E f + h c + h² b + O(h³)`, where `c` is the mean of the
velocity derivative of the solution of the Poisson equation along `gap`, divided by `-2m`. The order of the batches enters
`b` but not `c`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoMean

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep ChainStep BiasTerm BiasFormula EpoStep EpoWord EpoExp EpoAlg EpoCoeff EpoLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {β Ω : Type*} {Cv : ℝ}
  {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ} {p : Ω → ℝ}
  {w : Ω → List β} {m : ℕ}

theorem lag_kill {M : Type*} [AddCommGroup M] [Module ℝ M] {N : β → Module.End ℝ M} {ψ : M} (h : ∀ b, N b ψ = 0)
    (u : List β) : (u.map N).sum ψ = 0 ∧ lag N u ψ = 0 := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons b u ih =>
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.sum_cons]
      change N b ψ + (u.map N).sum ψ = 0
      rw [h, ih.1, add_zero]
    · change lag N u ψ + ((u.map N).sum ψ - (u.length : ℝ) • N b ψ) = 0
      rw [ih.1, ih.2, h, smul_zero, sub_zero, add_zero]

theorem Dop_congr {hV : ∀ z, 0 ≤ V z} {X Y : E × E → E × E} (hX : Fld V Γ X) (hY : Fld V Γ Y) (h : ∀ z, X z = Y z) :
    (Dop hX : Module.End ℝ (TS hV Γ)) = Dop hY := ext_TS fun φ z => by
  change fderiv ℝ φ.1 z (X z) = fderiv ℝ φ.1 z (Y z); rw [h]

theorem fld_nS (hV : ∀ z, 0 ≤ V z) (H : Reg V Γ s n S Kh h₀ R) (u : List β) :
    Fld V Γ fun z : E × E => ((0 : E), nS n u z.1) := by
  have := fld_sum (fld_nf hV H) hV u
  rwa [show (fun z : E × E => (u.map fun b => nf n b z).sum) = fun z => ((0 : E), nS n u z.1) from funext (sum_nf u)] at this

theorem fld_sS (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (u : List β) :
    Fld V Γ fun z : E × E => ((0 : E), (-(1 / 2 : ℝ)) • sS S u z.1 z.2) := by
  have := fld_sum (H.kb Q) Q.nonneg u
  rwa [show (fun z : E × E => (u.map fun b => kb S b z).sum) = fun z => ((0 : E), (-(1 / 2 : ℝ)) • sS S u z.1 z.2) from
    funext (sum_kb u)] at this

/-- The part of a word in `gap` grows slowly. -/
theorem sc_part [FiniteDimensional ℝ E] (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (u : List β) :
    SC V fun z : E × E => ((0 : E), ⟪nS n u z.1, z.2⟫ • nS n u z.1 - sS S u z.1 z.2) := by
  have k1 : SC V fun z : E × E => nS n u z.1 := SC.clm Q.nonneg (ContinuousLinearMap.snd ℝ E E) (fld_nS Q.nonneg H u).sc
  have k2 : SC V fun z : E × E => innerSL ℝ (nS n u z.1) := SC.clm Q.nonneg (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) k1
  have k3 := ExplNoise.SC_smul Q.nonneg (SC.app k2 (SC_snd Q)) k1
  have k4 : SC V fun z : E × E => (-(1 / 2 : ℝ)) • sS S u z.1 z.2 :=
    SC.clm Q.nonneg (ContinuousLinearMap.snd ℝ E E) (fld_sS Q H u).sc
  have k5 := SC.up Q.nonneg (k3.add (k4.smul 2))
  convert k5 using 2 with z
  refine Prod.ext rfl ?_
  change ⟪nS n u z.1, z.2⟫ • nS n u z.1 - sS S u z.1 z.2 = ⟪nS n u z.1, z.2⟫ • nS n u z.1 + (2 : ℝ) • (-(1 / 2 : ℝ)) • sS S u z.1 z.2
  module

variable [Fintype Ω] [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The coefficients of an epoch. -/
noncomputable def EF (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (γ : ℝ) (p : Ω → ℝ) (w : Ω → List β) : Tri E :=
  sF p fun ω => wF (TF s n S γ) (w ω)

section
variable (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R)
include Q H

theorem rep_two (φ : TS Q.nonneg Γ) :
    (EF s n S γ p w).2.1 φ.1 = ((∑ ω, p ω • (wt (Tb Q H γ) (w ω)).2.1 : Module.End ℝ (TS Q.nonneg Γ)) φ).1 := by
  funext z
  rw [sum_TS]
  exact sum_congr rfl fun ω _ => by rw [(rep_word Q H (w ω)).2.1 φ]; rfl

/-- The first-order coefficient of an epoch is `m` times the generator. -/
theorem first_coef (hp : Wt p) (hm : ∀ ω, (w ω).length = m) (zero : ∀ x, ∑ ω, p ω • nS n (w ω) x = 0) {φ : E × E → ℝ}
    (hφ : Test V Γ φ) : (EF s n S γ p w).1 φ = fun z => (m : ℝ) * gen s γ φ z := by
  funext z
  have e : ∀ ω, (wF (TF s n S γ) (w ω)).1 φ z = (m : ℝ) * gen s γ φ z + fderiv ℝ φ z (0, nS n (w ω) z.1) := fun ω => by
    have a := congrFun ((rep_word (γ := γ) Q H (w ω)).1 ⟨φ, hφ⟩) z
    change (wF (TF s n S γ) (w ω)).1 φ z = _ at a
    rw [a, wt_one (Tb_one Q H), hm, Dop_sum (fld_nf Q.nonneg H), rep_L0 Q H γ ⟨φ, hφ⟩]
    change (m : ℝ) • ((L0 Q H γ) ⟨φ, hφ⟩).1 z + fderiv ℝ φ z ((w ω).map fun b => nf n b z).sum = _
    rw [sum_nf]; rfl
  change ∑ ω, p ω * (wF (TF s n S γ) (w ω)).1 φ z = _
  simp only [e, mul_add, sum_add_distrib]
  rw [← sum_mul, hp.one, one_mul]
  have l : ∀ ω, p ω * fderiv ℝ φ z (0, nS n (w ω) z.1) =
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ E E)) (p ω • nS n (w ω) z.1) := fun ω => by rw [map_smul]; rfl
  simp only [l]
  rw [← _root_.map_sum, zero, map_zero, add_zero]

variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- The mean under the reference law as a functional of the operator. -/
theorem functional (P : Prd V Γ s pr) (φ : TS Q.nonneg Γ) : ∃ Λ : Module.End ℝ (TS Q.nonneg Γ) →ₗ[ℝ] ℝ,
    ∀ T, Λ T = J Q P (T φ) :=
  ⟨(J Q P).comp (LinearMap.applyₗ φ), fun _ => rfl⟩

omit [Fintype Ω] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace E] [BorelSpace E] in
/-- The errors do not see functions of the position. -/
theorem kill {φ : TS Q.nonneg Γ} {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ.1 z = f z.1 - c) (b : β) :
    (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ)) (L0 Q H γ φ) = 0 := Subtype.ext (funext fun z => by
  change fderiv ℝ (L0 Q H γ φ).1 z (nf n b z) = 0
  have k : (L0 Q H γ φ).1 = fun z : E × E => f z.1 - c := by rw [← rep_L0 Q H γ φ]; exact funext e
  refine fderiv_froz (L0 Q H γ φ).2.1.1 fun t => ?_
  rw [k]; simp [nf])

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace E] [BorelSpace E] in
theorem zero_sum (zero : ∀ x, ∑ ω, p ω • nS n (w ω) x = 0) :
    ∑ ω, p ω • ((w ω).map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum = 0 := ext_TS fun ψ z => by
  rw [sum_TS]
  have l : ∀ ω, p ω • (((w ω).map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum ψ).1 z =
      ((fderiv ℝ ψ.1 z).comp (ContinuousLinearMap.inr ℝ E E)) (p ω • nS n (w ω) z.1) := fun ω => by
    rw [Dop_sum (fld_nf Q.nonneg H), map_smul]
    change p ω • fderiv ℝ ψ.1 z ((w ω).map fun b => nf n b z).sum = _
    rw [sum_nf]; rfl
  simp only [l]
  rw [← _root_.map_sum, zero, map_zero]; rfl

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The part of one word. -/
theorem word_part (P : Prd V Γ s pr) (φ : TS Q.nonneg Γ) (u : List β) :
    J Q P (((1 / 2 : ℝ) • ((u.map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum *
        (u.map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum) +
        (u.map fun b => (Dop (H.kb Q b) : Module.End ℝ (TS Q.nonneg Γ))).sum) φ) =
      1 / 2 * ∫ z, fderiv ℝ φ.1 z (0, ⟪nS n u z.1, z.2⟫ • nS n u z.1 - sS S u z.1 z.2) ∂pr.prod (stdGaussian E) := by
  rw [← noise_mean Q P (fld_nS Q.nonneg H u) (fld_sS Q H u) φ, Dop_sum (fld_nf Q.nonneg H), Dop_sum (H.kb Q),
    Dop_congr _ (fld_nS Q.nonneg H u) (sum_nf u), Dop_congr _ (fld_sS Q H u) (sum_kb u)]

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem int_gap (P : Prd V Γ s pr) {φ : E × E → ℝ} (hφ : Test V Γ φ) :
    ∫ z, fderiv ℝ φ z (0, gap p w n S z.1 z.2) ∂pr.prod (stdGaussian E) = ∑ ω, p ω *
      ∫ z, fderiv ℝ φ z (0, ⟪nS n (w ω) z.1, z.2⟫ • nS n (w ω) z.1 - sS S (w ω) z.1 z.2) ∂pr.prod (stdGaussian E) := by
  have i : ∀ ω, Integrable (fun z : E × E => fderiv ℝ φ z (0, ⟪nS n (w ω) z.1, z.2⟫ • nS n (w ω) z.1 - sS S (w ω) z.1 z.2))
      (pr.prod (stdGaussian E)) := fun ω => P.int _ (SC.app hφ.1.fderiv (sc_part Q H (w ω)))
  have g : ∀ z : E × E, fderiv ℝ φ z (0, gap p w n S z.1 z.2) =
      ∑ ω, p ω * fderiv ℝ φ z (0, ⟪nS n (w ω) z.1, z.2⟫ • nS n (w ω) z.1 - sS S (w ω) z.1 z.2) := fun z => by
    have := _root_.map_sum ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ E E))
      (fun ω => p ω • (⟪nS n (w ω) z.1, z.2⟫ • nS n (w ω) z.1 - sS S (w ω) z.1 z.2)) univ
    simp only [map_smul, smul_eq_mul] at this
    exact this
  simp only [g]
  rw [integral_finsetSum _ fun ω _ => (i ω).const_mul _]
  exact sum_congr rfl fun ω _ => integral_const_mul _ _

omit [MeasurableSpace E] [BorelSpace E] in
/-- The mean second-order coefficient as an operator. -/
theorem mean_op (hp : Wt p) (hm : ∀ ω, (w ω).length = m) (zero : ∀ x, ∑ ω, p ω • nS n (w ω) x = 0) :
    ∑ ω, p ω • (wt (Tb Q H γ) (w ω)).2.1 = ((m : ℝ) ^ 2 / 2) • (L0 Q H γ * L0 Q H γ) +
      ∑ ω, p ω • ((1 / 2 : ℝ) • (((w ω).map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum *
        ((w ω).map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum) +
        ((w ω).map fun b => (Dop (H.kb Q b) : Module.End ℝ (TS Q.nonneg Γ))).sum) +
      (1 / 2 : ℝ) • (L0 Q H γ * (∑ ω, p ω • lag (fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))) (w ω)) -
        (∑ ω, p ω • lag (fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))) (w ω)) * L0 Q H γ) :=
  mean_two hp.one hm (Tb_one Q H) (Tb_two Q H) (nf_comm Q.nonneg H) (zero_sum Q H zero)

theorem mean_fun (P : Prd V Γ s pr) (φ : TS Q.nonneg Γ) : ∫ z, (EF s n S γ p w).2.1 φ.1 z ∂pr.prod (stdGaussian E) =
    J Q P ((∑ ω, p ω • (wt (Tb Q H γ) (w ω)).2.1 : Module.End ℝ (TS Q.nonneg Γ)) φ) := by
  rw [rep_two Q H φ]; rfl

omit [Fintype Ω] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem lag_mean (P : Prd V Γ s pr) {φ : TS Q.nonneg Γ} {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ.1 z = f z.1 - c) (u : List β) :
    J Q P ((lag (fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))) u * L0 Q H γ :
      Module.End ℝ (TS Q.nonneg Γ)) φ) = 0 := by
  rw [Module.End.mul_apply, (lag_kill (kill Q H e) u).2, map_zero]

/-- **The mean of the second-order coefficient of an epoch.** Only `gap` remains. The order of the batches does not matter,
because the right side `f(x)` of the Poisson equation does not depend on the velocity. -/
theorem half_gap (P : Prd V Γ s pr) (hp : Wt p) (hm : ∀ ω, (w ω).length = m) (zero : ∀ x, ∑ ω, p ω • nS n (w ω) x = 0)
    {φ : E × E → ℝ} (hφ : Test V Γ φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, (EF s n S γ p w).2.1 φ z ∂pr.prod (stdGaussian E) =
      1 / 2 * ∫ z, fderiv ℝ φ z (0, gap p w n S z.1 z.2) ∂pr.prod (stdGaussian E) := by
  obtain ⟨φ', hφ'⟩ : ∃ φ' : TS Q.nonneg Γ, φ'.1 = φ := ⟨⟨φ, hφ⟩, rfl⟩
  subst hφ'
  obtain ⟨Λ, hΛ⟩ := functional Q H P φ'
  have l1 : ∀ X, Λ (L0 Q H γ * X) = 0 := fun X => (hΛ _).trans (int_L0 Q P H γ (X φ'))
  have l2 := fun u => (hΛ _).trans (lag_mean Q H P e u)
  have l3 := fun u => (hΛ _).trans (word_part Q H P φ' u)
  have l4 : ∀ X Y : Module.End ℝ (TS Q.nonneg Γ), Λ (X - Y) = Λ X - Λ Y := fun X Y => map_sub Λ X Y
  rw [mean_fun Q H P φ', ← hΛ, mean_op Q H hp hm zero, map_add, map_add, map_smul, l1, smul_zero, zero_add, map_smul, l4, l1,
    sum_mul, _root_.map_sum, _root_.map_sum, int_gap Q H P hφ, mul_sum]
  simp only [map_smul, smul_mul_assoc, l2, l3, smul_eq_mul, mul_zero, sum_const_zero, sub_zero, add_zero]
  exact sum_congr rfl fun ω _ => by ring

end

end RTS.EpoMean
