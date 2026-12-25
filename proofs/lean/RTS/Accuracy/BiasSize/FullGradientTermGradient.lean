import RTS.Accuracy.BiasSize.NoiseTermGradient

/-!
# The full-gradient term as a velocity gradient (paper: `prop:bias-size`)

`mean_T0`: the mean of the third-order coefficient of the full-gradient step is the mean of two nested commutators of the
drift and the kick, since a word that starts with the refresh, with the Hamiltonian part or with the generator has mean zero.
`full_ibp`: integration by parts turns this mean into `E⟨∇_v φ, W₀⟩` with `W₀ = -Ds s / 4 - Δs / 12 - D²s[v, v] / 24`. With
`s = -∇L` this is `W₀ = H s / 4 + ∇ΔL / 12 + ∇_x (v · H v) / 24`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.ExplFull

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm BiasFormula MinibatchBias ExplGrad ExplNoise

/-- The third-order coefficient of a palindromic step: words with mean zero and two nested commutators. -/
theorem words {R : Type*} [Ring R] [Algebra ℝ R] {O A F U T₂ T₃ : R} (h1 : A * F = F * A + U) (h2 : A * U = U * A + T₂)
    (h3 : F * U = U * F + T₃) :
    (pal (ex O) (ex A) (ex F)).2.2 =
      ((2 : ℝ) • O + ((2 : ℝ) • A + F)) * ((1 / 6 : ℝ) • (((2 : ℝ) • O + ((2 : ℝ) • A + F)) * ((2 : ℝ) • O + ((2 : ℝ) • A + F)))) +
      O * ((-(1 / 6) : ℝ) • (O * ((2 : ℝ) • A + F)) + (1 / 3 : ℝ) • (((2 : ℝ) • A + F) * O) +
        (1 / 6 : ℝ) • (((2 : ℝ) • A + F) * ((2 : ℝ) • A + F))) +
      ((2 : ℝ) • A + F) * ((-(1 / 6) : ℝ) • (O * O) + (1 / 6 : ℝ) • (((2 : ℝ) • A + F) * O) -
        (1 / 3 : ℝ) • (O * ((2 : ℝ) • A + F))) - (1 / 6 : ℝ) • (T₂ + T₃) := by
  have u : U = A * F - F * A := by rw [h1]; abel
  have t2 : T₂ = A * U - U * A := by rw [h2]; abel
  have t3 : T₃ = F * U - U * F := by rw [h3]; abel
  rw [t2, t3, u]
  simp only [pal, tr, ex, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ} {s : E → E}

section fields

/-- The derivative of a slow function of the position is slow. -/
theorem SC_pos {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hV : ∀ z, 0 ≤ V z) {g : E → G}
    (hg : SC V fun z : E × E => g z.1) (dg : Differentiable ℝ g) : SC V fun z : E × E => fderiv ℝ g z.1 := by
  have a : SC V fun z : E × E => ((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inl ℝ E E))
      (fderiv ℝ (fun z : E × E => g z.1) z) := SC.clm hV _ hg.fderiv
  refine cast (congrArg (SC V) (funext fun z => ?_)) a
  have : HasFDerivAt (fun z : E × E => g z.1) ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    ((dg z.1).hasFDerivAt).comp z hasFDerivAt_fst
  rw [this.fderiv]
  ext u; simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem per_pos [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {c : E}
    (h : ∀ x, g (x + c) = g x) (x : E) : fderiv ℝ g (x + c) = fderiv ℝ g x := by
  have e : (fun y => g (y + c)) = g := funext h
  rw [← fderiv_comp_add_right, e]

/-- The commutator of the drift and the kick, and the two nested commutators. -/
noncomputable def W1 (s : E → E) (z : E × E) : E × E := ((-(1 / 2) : ℝ) • s z.1, (1 / 2 : ℝ) • fderiv ℝ s z.1 z.2)
noncomputable def W2 (s : E → E) (z : E × E) : E × E :=
  ((-(1 / 2) : ℝ) • fderiv ℝ s z.1 z.2, (1 / 4 : ℝ) • fderiv ℝ (fderiv ℝ s) z.1 z.2 z.2)
noncomputable def W3 (s : E → E) (z : E × E) : E × E := (0, fderiv ℝ s z.1 (s z.1))

theorem pair_sc (hV : ∀ z, 0 ≤ V z) {X Y : E × E → E} (hX : SC V X) (hY : SC V Y) : SC V fun z => ((X z, Y z) : E × E) := by
  have a : SC V fun z => ((X z, 0) : E × E) := SC.clm hV (ContinuousLinearMap.inl ℝ E E) hX
  refine cast (congrArg (SC V) (funext fun z => ?_)) (a.add (SC.up hV hY))
  simp

variable (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (hs : ContDiff ℝ ∞ s) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
include Q scs hs

theorem sD : SC V fun z : E × E => fderiv ℝ s z.1 := SC_pos Q.nonneg scs (hs.differentiable (by simp))

theorem sDD : SC V fun z : E × E => fderiv ℝ (fderiv ℝ s) z.1 :=
  SC_pos Q.nonneg (sD Q scs hs) ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp))

include ps

theorem fld1 : Fld V Γ (W1 s) :=
  ⟨pair_sc Q.nonneg (scs.smul _) ((StepSplitting.SC.app (sD Q scs hs) (SC_snd Q)).smul _), fun g hg z => by
    simp [W1, ps g hg, per_pos (ps g hg)]⟩

theorem fld2 : Fld V Γ (W2 s) :=
  ⟨pair_sc Q.nonneg ((StepSplitting.SC.app (sD Q scs hs) (SC_snd Q)).smul _)
    ((StepSplitting.SC.app (StepSplitting.SC.app (sDD Q scs hs) (SC_snd Q)) (SC_snd Q)).smul _), fun g hg z => by
    simp [W2, per_pos (ps g hg), per_pos (per_pos (ps g hg))]⟩

theorem fld3 : Fld V Γ (W3 s) :=
  ⟨SC.up Q.nonneg (StepSplitting.SC.app (sD Q scs hs) scs), fun g hg z => by simp [W3, ps g hg, per_pos (ps g hg)]⟩

end fields

section derivs
variable (hs : ContDiff ℝ ∞ s)
include hs

theorem d_kf (z c : E × E) : fderiv ℝ (kf s) z c = (0, fderiv ℝ s z.1 c.1) := by
  have h : HasFDerivAt (kf s) ((ContinuousLinearMap.inr ℝ E E).comp ((fderiv ℝ s z.1).comp (ContinuousLinearMap.fst ℝ E E))) z :=
    (ContinuousLinearMap.inr ℝ E E).hasFDerivAt.comp z
      (((hs.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst)
  rw [h.fderiv]; rfl

omit hs in
omit [FiniteDimensional ℝ E] in
theorem d_dr (z c : E × E) : fderiv ℝ (dr : E × E → E × E) z c = ((1 / 2 : ℝ) • c.2, 0) := by
  have h : HasFDerivAt (dr : E × E → E × E)
      ((ContinuousLinearMap.inl ℝ E E).comp ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ E E)) z :=
    (ContinuousLinearMap.inl ℝ E E).hasFDerivAt.comp z (hasFDerivAt_snd.const_smul (1 / 2 : ℝ))
  rw [h.fderiv]; rfl

theorem d_W1 (z c : E × E) : fderiv ℝ (W1 s) z c = ((-(1 / 2) : ℝ) • fderiv ℝ s z.1 c.1,
    (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ s) z.1 c.1 z.2 + fderiv ℝ s z.1 c.2)) := by
  have h1 : HasFDerivAt (fun z : E × E => s z.1) ((fderiv ℝ s z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    ((hs.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : E × E => fderiv ℝ s z.1)
      ((fderiv ℝ (fderiv ℝ s) z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    (((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst
  have h3 : HasFDerivAt (W1 s) _ z :=
    (h1.const_smul (-(1 / 2) : ℝ)).prodMk ((h2.clm_apply (hasFDerivAt_snd (p := z))).const_smul (1 / 2 : ℝ))
  rw [h3.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp [add_comm]

end derivs

section mean
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E} {S : β → E → E →L[ℝ] E}
  {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ} [MeasurableSpace E] [BorelSpace E]
  {pr : Measure E}

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
/-- **The mean of the third-order coefficient** of the full-gradient step. -/
theorem mean_T0 (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R) (hs : ContDiff ℝ ∞ s)
    {φ : E × E → ℝ} (h : Test V Γ φ) (γ : ℝ) :
    ∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) =
      -(1 / 6) * (∫ z, fderiv ℝ φ z (W2 s z) ∂pr.prod (stdGaussian E) + ∫ z, fderiv ℝ φ z (W3 s z) ∂pr.prod (stdGaussian E)) := by
  let φ' : TS Q.nonneg Γ := ⟨φ, h⟩
  let O : Module.End ℝ (TS Q.nonneg Γ) := OO Q Γ (γ / 2)
  let A : Module.End ℝ (TS Q.nonneg Γ) := Dop (fld_dr Q)
  let F : Module.End ℝ (TS Q.nonneg Γ) := Dop (fld_kf Q.nonneg H)
  have f1 := fld1 Q H.scs hs H.ps
  have f2 := fld2 Q H.scs hs H.ps
  have f3 := fld3 Q H.scs hs H.ps
  have c1 : A * F = F * A + Dop f1 := Dop_comm _ _ _ fun z => by
    rw [d_kf hs, d_dr]; simp [dr, kf, W1]
  have c2 : A * Dop f1 = Dop f1 * A + Dop f2 := Dop_comm _ _ _ fun z => by
    rw [d_W1 hs, d_dr]
    refine Prod.ext ?_ ?_
    · simp only [dr, W1, W2, Prod.fst_add, map_smul]; module
    · simp only [dr, W2, Prod.snd_add, map_smul, _root_.smul_apply, map_zero, add_zero, zero_add]; module
  have c3 : F * Dop f1 = Dop f1 * F + Dop f3 := Dop_comm _ _ _ fun z => by
    rw [d_W1 hs, d_kf hs]
    refine Prod.ext ?_ ?_
    · simp [kf, W3]
    · simp only [kf, W1, W3, Prod.snd_add, map_smul, map_zero, _root_.zero_apply, zero_add]; module
  have e : T0 s γ φ = ((pal (ex O) (ex A) (ex F)).2.2 φ').1 := (rep_full (γ := γ) Q H).2.2 φ'
  have jO : ∀ ψ : TS Q.nonneg Γ, J Q P (O ψ) = 0 := fun ψ => by
    change ∫ z, (OO Q Γ (γ / 2) ψ).1 z ∂pr.prod (stdGaussian E) = 0
    rw [← rep_gO Q (γ / 2) ψ]; exact int_gO Q P ψ.2.1 _
  have jD : ∀ ψ : TS Q.nonneg Γ, J Q P (((2 : ℝ) • A + F) ψ) = 0 := fun ψ => by
    refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) (P.score ψ.1 ψ.2)
    change (2 : ℝ) • fderiv ℝ ψ.1 z (dr z) + fderiv ℝ ψ.1 z (kf s z) = fderiv ℝ ψ.1 z (z.2, s z.1)
    rw [← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_
    · change (2 : ℝ) • ((1 / 2 : ℝ) • z.2) + 0 = z.2; module
    · change (2 : ℝ) • (0 : E) + s z.1 = s z.1; module
  have jL : ∀ ψ : TS Q.nonneg Γ, J Q P (((2 : ℝ) • O + ((2 : ℝ) • A + F)) ψ) = 0 := fun ψ => by
    rw [LinearMap.add_apply, map_add, jD, LinearMap.smul_apply, map_smul, jO, smul_zero, add_zero]
  rw [e]
  change J Q P ((pal (ex O) (ex A) (ex F)).2.2 φ') = _
  rw [words c1 c2 c3, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply, map_sub, map_add, map_add,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, jL, jO, jD, LinearMap.smul_apply, map_smul,
    LinearMap.add_apply, map_add]
  change (0 : ℝ) + 0 + 0 - (1 / 6 : ℝ) • (∫ z, fderiv ℝ φ z (W2 s z) ∂pr.prod (stdGaussian E) +
    ∫ z, fderiv ℝ φ z (W3 s z) ∂pr.prod (stdGaussian E)) = _
  rw [smul_eq_mul]; ring

end mean

section ibp
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- Integration by parts in the velocity along a field of the position. -/
theorem vel_field (Q : Quad V Cv) (P : Prd V Γ s pr) {e : E → E} (he : SC V fun z : E × E => e z.1) {ψ : E × E → ℝ}
    (h : SC V ψ) : ∫ z, ⟪z.2, e z.1⟫ * ψ z ∂pr.prod (stdGaussian E) =
      ∫ z, fderiv ℝ ψ z (0, e z.1) ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have i1 : SC V fun z : E × E => ⟪z.2, e z.1⟫ * ψ z := SC_mul Q.nonneg (SC_inner Q.nonneg (SC_snd Q) he) h
  have i2 : SC V fun z : E × E => fderiv ℝ ψ z (0, e z.1) := h.along (SC.up Q.nonneg he)
  rw [integral_prod _ (P.int _ i1), integral_prod _ (P.int _ i2)]
  exact integral_congr_ae (.of_forall fun x => (vel_ibp Q h x (e x)).2.2)

/-- Integration by parts in the position. -/
theorem pos_ibp (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (hs : ContDiff ℝ ∞ s)
    {ψ : E × E → ℝ} (h : Test V Γ ψ) (e : E) :
    ∫ z, dir (e, 0) ψ z ∂pr.prod (stdGaussian E) = -∫ z, ⟪s z.1, e⟫ * ψ z ∂pr.prod (stdGaussian E) := by
  have V0 := Q.nonneg
  let Y : E × E → E × E := fun z => (z.2, s z.1)
  have sY : SC V Y := pair_sc V0 (SC_snd Q) scs
  let g : E × E → ℝ := fun z => ⟪z.2, e⟫ * ψ z
  have tg : Test V Γ g := ⟨SC_mul V0 (SC_inner V0 (SC_snd Q) (SC.const V0 e)) h.1, fun c hc z => by
    simp only [g, h.2 c hc z, Prod.snd_add, add_zero]⟩
  have e1 : ∀ z, fderiv ℝ g z (z.2, s z.1) = ⟪s z.1, e⟫ * ψ z + ⟪z.2, e⟫ * along Y ψ z := fun z => by
    have h1 : HasFDerivAt (fun z : E × E => ⟪z.2, e⟫) ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)) z := by
      have := ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt (x := z)
      refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
      exact real_inner_comm _ _
    have h2 := (h.1.1.differentiable (by simp)).differentiableAt.hasFDerivAt (x := z)
    have h3 : HasFDerivAt g _ z := h1.mul h2
    rw [h3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, smul_eq_mul, along, Y, real_inner_comm e]
    ring
  have i1 : SC V fun z : E × E => ⟪s z.1, e⟫ * ψ z := SC_mul V0 (SC_inner V0 scs (SC.const V0 e)) h.1
  have i2 : SC V fun z : E × E => ⟪z.2, e⟫ * along Y ψ z :=
    SC_mul V0 (SC_inner V0 (SC_snd Q) (SC.const V0 e)) (h.1.along sY)
  have z0 := P.score g tg
  simp only [e1] at z0
  rw [integral_add (P.int _ i1) (P.int _ i2), vel_field Q P (e := fun _ => e) (SC.const V0 e) (h.1.along sY)] at z0
  have e2 : ∀ z, fderiv ℝ (along Y ψ) z (0, e) = along Y (dir (0, e) ψ) z + dir (e, 0) ψ z := fun z => by
    have k := dir_along h.1 sY (0, e) z
    have : fderiv ℝ Y z (0, e) = (e, 0) := by
      have h1 : HasFDerivAt Y ((ContinuousLinearMap.snd ℝ E E).prod ((fderiv ℝ s z.1).comp (ContinuousLinearMap.fst ℝ E E))) z :=
        hasFDerivAt_snd.prodMk (((hs.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst)
      rw [h1.fderiv]; simp
    rw [this] at k
    exact k
  simp only [e2] at z0
  rw [integral_add (P.int _ ((SC_dir V0 _ h.1).along sY)) (P.int _ (SC_dir V0 _ h.1)),
    show ∫ z, along Y (dir (0, e) ψ) z ∂pr.prod (stdGaussian E) = 0 from P.score _ (test_dir V0 h _)] at z0
  linarith

/-- The Laplacian of the score. -/
noncomputable def lapS (s : E → E) (x : E) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ s) x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

theorem SC_lapS (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (hs : ContDiff ℝ ∞ s) : SC V fun z : E × E => lapS s z.1 :=
  SC.sum _ Q.nonneg fun _ _ =>
    StepSplitting.SC.app (StepSplitting.SC.app (sDD Q scs hs) (SC.const Q.nonneg _)) (SC.const Q.nonneg _)

/-- The derivative in the position is moved to a derivative in the velocity. -/
theorem drift_ibp (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (hs : ContDiff ℝ ∞ s)
    (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x) (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫)
    {φ : E × E → ℝ} (h : Test V Γ φ) :
    ∫ z, fderiv ℝ φ z (fderiv ℝ s z.1 z.2, 0) ∂pr.prod (stdGaussian E) =
      -∫ z, fderiv ℝ φ z (0, fderiv ℝ s z.1 (s z.1)) ∂pr.prod (stdGaussian E) -
        ∫ z, fderiv ℝ φ z (0, lapS s z.1) ∂pr.prod (stdGaussian E) := by
  let b := stdOrthonormalBasis ℝ E
  have V0 := Q.nonneg
  have D1 := sD Q scs hs
  have D2 := sDD Q scs hs
  have Db : ∀ i, SC V fun z : E × E => fderiv ℝ s z.1 (b i) := fun i => StepSplitting.SC.app D1 (SC.const V0 _)
  let g : Fin (Module.finrank ℝ E) → E × E → ℝ := fun i z => fderiv ℝ φ z (0, fderiv ℝ s z.1 (b i))
  have tg : ∀ i, Test V Γ (g i) := fun i => ⟨h.1.along (SC.up V0 (Db i)),
    along_inv h.2 (X := fun z => (0, fderiv ℝ s z.1 (b i))) fun c hc z => by simp [per_pos (ps c hc)]⟩
  have sL : ∀ i, SC V fun z : E × E => fderiv ℝ φ z (0, fderiv ℝ (fderiv ℝ s) z.1 (b i) (b i)) := fun i =>
    h.1.along (SC.up V0 (StepSplitting.SC.app (StepSplitting.SC.app D2 (SC.const V0 _)) (SC.const V0 _)))
  -- the field in the basis
  have up : ∀ (z : E × E) (y : E), fderiv ℝ φ z (y, 0) = ∑ i, ⟪y, b i⟫ * dir (b i, 0) φ z := fun z y => by
    rw [← gx_inner, gx, sum_inner]
    exact sum_congr rfl fun i _ => by rw [inner_smul_left, conj_trivial, real_inner_comm, mul_comm]
  have dn : ∀ (z : E × E) (Y : Fin (Module.finrank ℝ E) → E),
      ∑ i, fderiv ℝ φ z (0, Y i) = fderiv ℝ φ z (0, ∑ i, Y i) := fun z Y => by
    simp only [← gv_inner, inner_sum]
  have e1 : ∀ z : E × E, fderiv ℝ φ z (fderiv ℝ s z.1 z.2, 0) =
      ∑ i, ⟪z.2, fderiv ℝ s z.1 (b i)⟫ * dir (b i, 0) φ z := fun z => by
    rw [up]; exact sum_congr rfl fun i _ => by rw [sym]
  have i1 : ∀ i, SC V fun z : E × E => ⟪z.2, fderiv ℝ s z.1 (b i)⟫ * dir (b i, 0) φ z := fun i =>
    SC_mul V0 (SC_inner V0 (SC_snd Q) (Db i)) (SC_dir V0 _ h.1)
  -- one term
  have one : ∀ i, ∫ z, ⟪z.2, fderiv ℝ s z.1 (b i)⟫ * dir (b i, 0) φ z ∂pr.prod (stdGaussian E) =
      -∫ z, ⟪s z.1, b i⟫ * g i z ∂pr.prod (stdGaussian E) -
        ∫ z, fderiv ℝ φ z (0, fderiv ℝ (fderiv ℝ s) z.1 (b i) (b i)) ∂pr.prod (stdGaussian E) := fun i => by
    rw [vel_field Q P (e := fun x => fderiv ℝ s x (b i)) (Db i) (SC_dir V0 (b i, 0) h.1), ← pos_ibp Q P scs hs (tg i) (b i),
      ← integral_sub (P.int _ (SC_dir V0 _ (tg i).1)) (P.int _ (sL i))]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have k1 := dir_along h.1 (SC.up V0 (Db i)) (b i, 0) z
    have k2 : fderiv ℝ (fun z : E × E => ((0 : E), fderiv ℝ s z.1 (b i))) z (b i, 0) =
        (0, fderiv ℝ (fderiv ℝ s) z.1 (b i) (b i)) := by
      have h2 : HasFDerivAt (fun z : E × E => fderiv ℝ s z.1)
          ((fderiv ℝ (fderiv ℝ s) z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
        (((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst
      have h3 : HasFDerivAt (fun z : E × E => ((0 : E), fderiv ℝ s z.1 (b i))) _ z :=
        (hasFDerivAt_const (0 : E) z).prodMk (h2.clm_apply (hasFDerivAt_const (b i) z))
      rw [h3.fderiv]; simp
    rw [k2] at k1
    change fderiv ℝ (dir (b i, 0) φ) z (0, fderiv ℝ s z.1 (b i)) = dir (b i, 0) (g i) z -
      fderiv ℝ φ z (0, fderiv ℝ (fderiv ℝ s) z.1 (b i) (b i))
    have k3 : dir (b i, 0) (g i) z = _ := k1
    rw [k3, add_sub_cancel_right]; rfl
  simp only [e1]
  rw [integral_finsetSum _ fun i _ => P.int _ (i1 i), sum_congr rfl fun i _ => one i, sum_sub_distrib, sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => P.int _ (sL i),
    ← integral_finsetSum _ fun i _ => P.int _ (SC_mul V0 (SC_inner V0 scs (SC.const V0 _)) (tg i).1)]
  congr 2
  · refine congrArg _ (funext fun z => ?_)
    have : ∀ i, ⟪s z.1, b i⟫ * g i z = fderiv ℝ φ z (0, ⟪s z.1, b i⟫ • fderiv ℝ s z.1 (b i)) := fun i => by
      rw [← gv_inner, inner_smul_right, gv_inner]
    simp only [this]
    rw [dn]
    congr 2
    have hz := b.sum_repr' (s z.1)
    conv_rhs => rw [← hz, _root_.map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, real_inner_comm]
  · exact funext fun z => dn z _

/-- **The field of the full-gradient term.** -/
noncomputable def W0 (s : E → E) (z : E × E) : E :=
  (-(1 / 4) : ℝ) • fderiv ℝ s z.1 (s z.1) - (1 / 12 : ℝ) • lapS s z.1 -
    (1 / 24 : ℝ) • fderiv ℝ (fderiv ℝ s) z.1 z.2 z.2

theorem SC_W0 (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (hs : ContDiff ℝ ∞ s) : SC V (W0 s) := by
  have a := ((StepSplitting.SC.app (sD Q scs hs) scs).smul (-(1 / 4) : ℝ)).add
    (((SC_lapS Q scs hs).smul (-(1 / 12) : ℝ)).add
      ((StepSplitting.SC.app (StepSplitting.SC.app (sDD Q scs hs) (SC_snd Q)) (SC_snd Q)).smul (-(1 / 24) : ℝ)))
  refine cast (congrArg (SC V) (funext fun z => ?_)) a
  simp only [W0]; module

variable {β : Type*} [Fintype β] [MeasurableSpace β] {n : β → E → E} {S : β → E → E →L[ℝ] E}
  {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ}

/-- **The full-gradient term in the mean** is the mean of `⟨∇_v φ, W₀⟩`. -/
theorem full_ibp (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R) (hs : ContDiff ℝ ∞ s)
    (sym : ∀ x a c, ⟪fderiv ℝ s x a, c⟫ = ⟪a, fderiv ℝ s x c⟫) {φ : E × E → ℝ} (h : Test V Γ φ) (γ : ℝ) :
    ∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) = ∫ z, ⟪gv φ z, W0 s z⟫ ∂pr.prod (stdGaussian E) := by
  have V0 := Q.nonneg
  have D1 := sD Q H.scs hs
  have D2 := sDD Q H.scs hs
  have a1 : SC V fun z : E × E => fderiv ℝ φ z (fderiv ℝ s z.1 z.2, 0) :=
    h.1.along (SC.clm V0 (ContinuousLinearMap.inl ℝ E E) (StepSplitting.SC.app D1 (SC_snd Q)))
  have a2 : SC V fun z : E × E => fderiv ℝ φ z (0, fderiv ℝ (fderiv ℝ s) z.1 z.2 z.2) :=
    h.1.along (SC.up V0 (StepSplitting.SC.app (StepSplitting.SC.app D2 (SC_snd Q)) (SC_snd Q)))
  have a3 : SC V fun z : E × E => fderiv ℝ φ z (0, fderiv ℝ s z.1 (s z.1)) :=
    h.1.along (SC.up V0 (StepSplitting.SC.app D1 H.scs))
  have a4 : SC V fun z : E × E => fderiv ℝ φ z (0, lapS s z.1) := h.1.along (SC.up V0 (SC_lapS Q H.scs hs))
  have e2 : ∀ z : E × E, fderiv ℝ φ z (W2 s z) = -(1 / 2) * fderiv ℝ φ z (fderiv ℝ s z.1 z.2, 0) +
      1 / 4 * fderiv ℝ φ z (0, fderiv ℝ (fderiv ℝ s) z.1 z.2 z.2) := fun z => by
    have : W2 s z = (-(1 / 2) : ℝ) • ((fderiv ℝ s z.1 z.2, 0) : E × E) +
        (1 / 4 : ℝ) • ((0, fderiv ℝ (fderiv ℝ s) z.1 z.2 z.2) : E × E) := by simp [W2]
    rw [this, map_add, map_smul, map_smul]; rfl
  have e0 : ∀ z : E × E, ⟪gv φ z, W0 s z⟫ = -(1 / 4) * fderiv ℝ φ z (0, fderiv ℝ s z.1 (s z.1)) +
      -(1 / 12) * fderiv ℝ φ z (0, lapS s z.1) - 1 / 24 * fderiv ℝ φ z (0, fderiv ℝ (fderiv ℝ s) z.1 z.2 z.2) := fun z => by
    rw [W0, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right, gv_inner, gv_inner,
      gv_inner]; ring
  have j : ∀ (c : ℝ) {f : E × E → ℝ}, SC V f → Integrable (fun z => c * f z) (pr.prod (stdGaussian E)) := fun c f hf =>
    (P.int _ hf).const_mul c
  rw [mean_T0 Q P H hs h γ]
  simp only [e2, e0]
  rw [integral_add (j _ a1) (j _ a2), int_three (P.int _ a3) (P.int _ a4) (P.int _ a2)]
  simp only [integral_const_mul]
  rw [drift_ibp Q P H.scs hs H.ps sym h]
  change -(1 / 6) * (_ + ∫ z, fderiv ℝ φ z (0, fderiv ℝ s z.1 (s z.1)) ∂pr.prod (stdGaussian E)) = _
  ring

end ibp

end RTS.ExplFull
