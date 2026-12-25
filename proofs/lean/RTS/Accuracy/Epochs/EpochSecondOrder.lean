import RTS.Accuracy.Epochs.EpochExpansions
import RTS.Accuracy.Epochs.WordSecondOrderAlgebra
import RTS.Accuracy.BiasSize.PoissonVelocityGradient

/-!
# The second-order coefficient of an epoch (paper: `thm:epochs`)

The coefficients of a step with a given batch as operators on test functions (`rep_b`), and those of words (`rep_word`). The
mean of the second-order coefficient of a random word under the reference law `π ⊗ N(0, I)` is `half_gap`: only the difference
`gap` between the covariance of the sum of the errors of an epoch and the sum of the estimates remains, if the equation
`gen φ = g - E g` has a right side that depends on the position alone. The order of the batches does not matter.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoCoeff

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep ChainStep BiasTerm BiasFormula EpoStep EpoWord EpoExp EpoAlg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {β Ω : Type*} {Cv : ℝ}
  {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ}

/-- The sum of the errors over a word. -/
def nS (n : β → E → E) (u : List β) (x : E) : E := (u.map fun b => n b x).sum

/-- The sum of the estimates over a word. -/
def sS (S : β → E → E →L[ℝ] E) (u : List β) (x : E) : E →L[ℝ] E := (u.map fun b => S b x).sum

/-- **What the damping leaves over an epoch**: the mean of `⟪n_w, v⟫ n_w - S_w v`, where `n_w` is the sum of the errors of
the word and `S_w` the sum of the estimates. It vanishes when the damping matches the covariance of the sum of the errors. -/
noncomputable def gap [Fintype Ω] (p : Ω → ℝ) (w : Ω → List β) (n : β → E → E) (S : β → E → E →L[ℝ] E) (x v : E) : E :=
  ∑ ω, p ω • (⟪nS n (w ω) x, v⟫ • nS n (w ω) x - sS S (w ω) x v)

theorem fld_nf (hV : ∀ z, 0 ≤ V z) (H : Reg V Γ s n S Kh h₀ R) (b : β) : Fld V Γ (nf n b) :=
  ⟨SC.up hV (H.scn b), fun g hg z => by simp [nf, H.pn b g hg]⟩

section words
variable {hV : ∀ z, 0 ≤ V z}

theorem Dop_zero {X : E × E → E × E} (hX : Fld V Γ X) (h : ∀ z, X z = 0) : (Dop hX : Module.End ℝ (TS hV Γ)) = 0 :=
  ext_TS fun φ z => by
    change fderiv ℝ φ.1 z (X z) = 0
    rw [h, map_zero]

/-- A field that is a sum over a word. -/
theorem fld_sum {X : β → E × E → E × E} (hX : ∀ b, Fld V Γ (X b)) (hV : ∀ z, 0 ≤ V z) (u : List β) :
    Fld V Γ fun z => (u.map fun b => X b z).sum := by
  induction u with
  | nil => exact ⟨SC.const hV 0, fun _ _ _ => rfl⟩
  | cons b u ih =>
    exact ⟨by simpa only [List.map_cons, List.sum_cons] using (hX b).sc.add ih.sc,
      fun g hg z => by simp only [(hX _).inv g hg z]⟩

theorem Dop_sum {X : β → E × E → E × E} (hX : ∀ b, Fld V Γ (X b)) (u : List β) :
    (u.map fun b => (Dop (hX b) : Module.End ℝ (TS hV Γ))).sum = Dop (fld_sum hX hV u) := by
  induction u with
  | nil => exact (Dop_zero _ fun z => rfl).symm
  | cons b u ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Dop_add _ _ _ fun z => by rw [List.map_cons, List.sum_cons]).symm

theorem sum_nf (u : List β) (z : E × E) : (u.map fun b => nf n b z).sum = (0, nS n u z.1) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.map_cons, List.sum_cons, ih, nS, nS, List.map_cons, List.sum_cons]; simp [nf]

theorem sum_kb (u : List β) (z : E × E) : (u.map fun b => kb S b z).sum = (0, (-(1 / 2 : ℝ)) • sS S u z.1 z.2) := by
  induction u with
  | nil => exact Prod.ext rfl (by simp [sS])
  | cons b u ih =>
    have e : sS S (b :: u) z.1 z.2 = S b z.1 z.2 + sS S u z.1 z.2 := by rw [sS, List.map_cons, List.sum_cons]; rfl
    rw [List.map_cons, List.sum_cons, ih, e, smul_add]
    simp [kb]

end words

variable [FiniteDimensional ℝ E]

/-- The generator on test functions. -/
noncomputable def L0 (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (γ : ℝ) : Module.End ℝ (TS Q.nonneg Γ) :=
  (2 : ℝ) • OO Q Γ (γ / 2) + (2 : ℝ) • Dop (fld_dr Q) + Dop (H.kf Q.nonneg)

theorem rep_L0 (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (γ : ℝ) :
    Rep Q.nonneg Γ (gen s γ) (L0 Q H γ) := fun φ => funext fun z => by
  change _ = (2 : ℝ) • (OO Q Γ (γ / 2) φ).1 z + (2 : ℝ) • along dr φ.1 z + along (kf s) φ.1 z
  rw [← rep_gO Q (γ / 2) φ, gen_split Q.nonneg φ.2.1]

section batch
variable [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The coefficients of the step with the batch `b` as operators. -/
noncomputable def Tb (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (γ : ℝ) (b : β) :
    Module.End ℝ (TS Q.nonneg Γ) × Module.End ℝ (TS Q.nonneg Γ) × Module.End ℝ (TS Q.nonneg Γ) :=
  pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q))) (Dop (H.ka Q.nonneg b),
    (1 / 2 : ℝ) • (Dop (H.ka Q.nonneg b) * Dop (H.ka Q.nonneg b)) + Dop (H.kb Q b),
    (1 / 6 : ℝ) • (Dop (H.ka Q.nonneg b) * Dop (H.ka Q.nonneg b) * Dop (H.ka Q.nonneg b)) +
      Dop (H.kb Q b) * Dop (H.ka Q.nonneg b))

omit [FiniteDimensional ℝ E] in
theorem sum_dirac (b : β) (f : β → ℝ) : ∑ c, (dirac b : Measure β).real {c} • f c = f b := by
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    rw [measureReal_def, dirac_apply' _ (measurableSet_singleton c), Set.indicator_of_notMem (by simpa using hc.symm)]; simp
  · intro h; exact (h (mem_univ b)).elim

theorem rep_b (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) : Rep3 Q.nonneg Γ (TF s n S γ b) (Tb Q H γ b) := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  have k : Rep3 Q.nonneg Γ (tK s n S (dirac b)) (Dop (H.ka Q.nonneg b),
      (1 / 2 : ℝ) • (Dop (H.ka Q.nonneg b) * Dop (H.ka Q.nonneg b)) + Dop (H.kb Q b),
      (1 / 6 : ℝ) • (Dop (H.ka Q.nonneg b) * Dop (H.ka Q.nonneg b) * Dop (H.ka Q.nonneg b)) +
        Dop (H.kb Q b) * Dop (H.ka Q.nonneg b)) :=
    ⟨fun φ => funext fun z => sum_dirac b fun b => along (ka s n b) φ.1 z, fun φ => funext fun z => sum_dirac b fun b =>
      (1 / 2 : ℝ) • along (ka s n b) (along (ka s n b) φ.1) z + along (kb S b) φ.1 z, fun φ => funext fun z =>
      sum_dirac b fun b => (1 / 6 : ℝ) • along (ka s n b) (along (ka s n b) (along (ka s n b) φ.1)) z +
        along (kb S b) (along (ka s n b) φ.1) z⟩
  exact (((o.tr a).tr k).tr a).tr o

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem Tb_one (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) :
    (Tb Q H γ b).1 = L0 Q H γ + Dop (fld_nf Q.nonneg H b) := by
  have ad : (Dop (H.ka Q.nonneg b) : Module.End ℝ (TS Q.nonneg Γ)) = Dop (H.kf Q.nonneg) + Dop (fld_nf Q.nonneg H b) :=
    Dop_add _ _ _ fun z => by simp [ka, kf, nf]
  rw [Tb, pal_one, ad, L0, add_assoc, add_assoc, add_assoc]

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem Tb_two (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) :
    (Tb Q H γ b).2.1 = (1 / 2 : ℝ) • ((Tb Q H γ b).1 * (Tb Q H γ b).1) + Dop (H.kb Q b) := by
  rw [Tb, pal_two, pal_one]; module

/-- **The coefficients of a word** are the products of those of its letters. -/
theorem rep_word (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (u : List β) :
    Rep3 Q.nonneg Γ (wF (TF s n S γ) u) (wt (Tb Q H γ) u) := by
  induction u with
  | nil => exact ⟨fun φ => rfl, fun φ => rfl, fun φ => rfl⟩
  | cons b u ih => exact (rep_b Q H b).tr ih

omit [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The errors depend on the position alone, so their derivatives commute. -/
theorem nf_comm (hV : ∀ z, 0 ≤ V z) (H : Reg V Γ s n S Kh h₀ R) (b c : β) :
    (Dop (fld_nf hV H b) * Dop (fld_nf hV H c) : Module.End ℝ (TS hV Γ)) = Dop (fld_nf hV H c) * Dop (fld_nf hV H b) := by
  have z0 : Fld V Γ fun _ => (0 : E × E) := fld_const hV 0
  have up : ∀ b z (c : E), fderiv ℝ (nf n b) z (0, c) = 0 := fun b z c => fderiv_froz (fld_nf hV H b).sc.1 fun t => by
    obtain ⟨x, v⟩ := z; simp [nf]
  rw [Dop_comm (fld_nf hV H b) (fld_nf hV H c) z0 fun z => ?_, Dop_zero z0 fun _ => rfl, add_zero]
  change fderiv ℝ (nf n c) z (0, _) = fderiv ℝ (nf n b) z (0, _) + 0
  rw [up, up, add_zero]

end batch

section mean
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- The generator has mean zero under the reference law. -/
theorem int_L0 (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Reg V Γ s n S Kh h₀ R) (γ : ℝ) (φ : TS Q.nonneg Γ) :
    J Q P (L0 Q H γ φ) = 0 := by
  change ∫ z, (L0 Q H γ φ).1 z ∂pr.prod (stdGaussian E) = 0
  have e1 : ∀ z, (L0 Q H γ φ).1 z = fderiv ℝ φ.1 z (z.2, s z.1) + gO γ φ.1 z := fun z => by
    have q : ((z.2, s z.1) : E × E) = (2 : ℝ) • dr z + kf s z := by
      refine Prod.ext ?_ ?_
      · change z.2 = (2 : ℝ) • ((1 / 2 : ℝ) • z.2) + 0; module
      · change s z.1 = (2 : ℝ) • (0 : E) + s z.1; module
    rw [← rep_L0 Q H γ φ, gen_split Q.nonneg φ.2.1, q, map_add, map_smul]
    simp only [gO, along, smul_eq_mul]; ring
  simp only [e1]
  have t := (test_gO Q γ φ.2).1
  have f : SC V fun z => fderiv ℝ φ.1 z (z.2, s z.1) := by
    have : SC V fun z : E × E => ((z.2, s z.1) : E × E) := by
      have := ((fld_dr (Γ := Γ) Q).sc.smul 2).add (H.kf Q.nonneg).sc
      convert this using 2 with z
      refine Prod.ext ?_ ?_
      · change z.2 = (2 : ℝ) • ((1 / 2 : ℝ) • z.2) + 0; module
      · change s z.1 = (2 : ℝ) • (0 : E) + s z.1; module
    exact SC.app φ.2.1.fderiv this
  rw [integral_add (P.int _ f) (P.int _ t), P.score φ.1 φ.2, int_gO Q P φ.2.1, add_zero]

/-- **Noise in the velocity under the reference law.** For fields `(0, a(x))` and `(0, c(x, v))` the operator
`½ (a·∇ᵥ)² - ½ c·∇ᵥ` has the mean of `½ (⟪a, v⟫ a - c)·∇ᵥ`. -/
theorem noise_mean (Q : Quad V Cv) (P : Prd V Γ s pr) {a : E → E} {c : E × E → E}
    (ha : Fld V Γ fun z : E × E => ((0 : E), a z.1)) (hc : Fld V Γ fun z : E × E => ((0 : E), (-(1 / 2 : ℝ)) • c z))
    (φ : TS Q.nonneg Γ) :
    J Q P (((1 / 2 : ℝ) • (Dop ha * Dop ha) + Dop hc : Module.End ℝ (TS Q.nonneg Γ)) φ) =
      1 / 2 * ∫ z, fderiv ℝ φ.1 z (0, ⟪a z.1, z.2⟫ • a z.1 - c z) ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have froz : ∀ z : E × E, along (fun z : E × E => ((0 : E), a z.1)) (along (fun z : E × E => ((0 : E), a z.1)) φ.1) z =
      dir (0, a z.1) (dir (0, a z.1) φ.1) z := by
    intro z
    change _ = along (fun _ => ((0 : E), a z.1)) (along (fun _ => ((0 : E), a z.1)) φ.1) z
    rw [along_two φ.2.1 ha.sc, along_two φ.2.1 (SC.const Q.nonneg _), fderiv_froz ha.sc.1 fun t => ?_]
    · simp
    · obtain ⟨x, v⟩ := z; simp
  have eT : ∀ z, (((1 / 2 : ℝ) • (Dop ha * Dop ha) + Dop hc : Module.End ℝ (TS Q.nonneg Γ)) φ).1 z =
      1 / 2 * dir (0, a z.1) (dir (0, a z.1) φ.1) z - 1 / 2 * fderiv ℝ φ.1 z (0, c z) := fun z => by
    change (1 / 2 : ℝ) • along (fun z : E × E => ((0 : E), a z.1)) (along (fun z : E × E => ((0 : E), a z.1)) φ.1) z +
      fderiv ℝ φ.1 z ((0 : E), (-(1 / 2 : ℝ)) • c z) = _
    have : ((0 : E), (-(1 / 2 : ℝ)) • c z) = (-(1 / 2 : ℝ)) • ((0 : E), c z) := by simp
    rw [froz, this, map_smul]; simp only [smul_eq_mul]; ring
  have eR : ∀ z : E × E, fderiv ℝ φ.1 z (0, ⟪a z.1, z.2⟫ • a z.1 - c z) =
      ⟪z.2, a z.1⟫ * dir (0, a z.1) φ.1 z - fderiv ℝ φ.1 z (0, c z) := fun z => by
    have : ((0 : E), ⟪a z.1, z.2⟫ • a z.1 - c z) = ⟪a z.1, z.2⟫ • ((0 : E), a z.1) - ((0 : E), c z) := by simp
    rw [this, map_sub, map_smul, smul_eq_mul, real_inner_comm]; rfl
  -- slow growth of the functions
  have sD : SC V fun z : E × E => dir (0, a z.1) (dir (0, a z.1) φ.1) z := by
    have := (Dop ha (Dop ha φ)).2.1
    rwa [show (Dop ha (Dop ha φ)).1 = fun z : E × E => dir (0, a z.1) (dir (0, a z.1) φ.1) z from funext froz] at this
  have sC : SC V fun z : E × E => fderiv ℝ φ.1 z (0, c z) := by
    have : SC V fun z : E × E => ((0 : E), c z) := by
      have := hc.sc.smul (-2)
      convert this using 2 with z
      refine Prod.ext (by simp) ?_
      change c z = (-2 : ℝ) • (-(1 / 2 : ℝ)) • c z
      module
    exact SC.app φ.2.1.fderiv this
  have sA : SC V fun z : E × E => ⟪z.2, a z.1⟫ * dir (0, a z.1) φ.1 z := by
    have k1 : SC V fun z : E × E => a z.1 := SC.clm Q.nonneg (ContinuousLinearMap.snd ℝ E E) ha.sc
    have k2 : SC V fun z : E × E => innerSL ℝ z.2 := SC.clm Q.nonneg (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (SC_snd Q)
    exact ExplGrad.SC_mul Q.nonneg (SC.app k2 k1) (φ.2.1.along ha.sc)
  -- integration by parts at a fixed position
  have ibp : ∫ z, dir (0, a z.1) (dir (0, a z.1) φ.1) z ∂pr.prod (stdGaussian E) =
      ∫ z : E × E, ⟪z.2, a z.1⟫ * dir (0, a z.1) φ.1 z ∂pr.prod (stdGaussian E) := by
    rw [integral_prod _ (P.int _ sD), integral_prod _ (P.int _ sA)]
    exact integral_congr_ae (.of_forall fun x => (vel_ibp Q (SC_dir Q.nonneg (0, a x) φ.2.1) x (a x)).2.2.symm)
  change ∫ z, (((1 / 2 : ℝ) • (Dop ha * Dop ha) + Dop hc : Module.End ℝ (TS Q.nonneg Γ)) φ).1 z ∂pr.prod (stdGaussian E) = _
  simp only [eT, eR]
  rw [integral_sub ((P.int _ sD).const_mul _) ((P.int _ sC).const_mul _), integral_const_mul, integral_const_mul, ibp,
    integral_sub (P.int _ sA) (P.int _ sC)]
  ring

end mean

end RTS.EpoCoeff
