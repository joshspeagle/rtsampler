import RTS.Bias.RadialTargets.BiasFromAdjoint
import RTS.Dynamics.Flow.FlowInvariance

/-!
# The refreshed chain as a kernel, and its adjoint (paper: `eq:Pop`, `lem:gc-identity`)

`ker ν F` is the law of `F (x, θ)` with `θ ~ ν`. The structure `Rev` says that the pair `(x, F (x, θ))`, weighted by `exp (-W)`, has the
law of the pair `(F (x, θ), x)`. Reversal of the trajectory gives it for the discrete trajectory with the energy error `W`
(`rev_run`), and for the flow map with `W = 0` (`rev_flow`). It turns means over the start into means over the end, so that the density of
`π T` is `dn = E exp (-W)` and the adjoint of `T` is `adj a = E (a (x_K) exp (-W))`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasKernel

open Sampler BiasHarris BiasAbstract

section abstract_part

variable {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ]

/-- The law of `F (x, θ)` with `θ ~ ν`, as a kernel in `x`. -/
noncomputable def ker (ν : Measure Θ) (F : X × Θ → Y) : Kernel X Y := (Kernel.id ×ₖ Kernel.const X ν).map F

variable {ν : Measure Θ} [IsProbabilityMeasure ν] {F : X × Θ → Y}

theorem ker_apply (hF : Measurable F) (x : X) : ker ν F x = ν.map fun θ => F (x, θ) := by
  rw [ker, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hF measurable_prodMk_left]
  rfl

theorem markov_ker (hF : Measurable F) : IsMarkovKernel (ker ν F) :=
  Kernel.IsMarkovKernel.map _ hF

theorem lintegral_ker (hF : Measurable F) {f : Y → ℝ≥0∞} (hf : Measurable f) (x : X) :
    ∫⁻ y, f y ∂ker ν F x = ∫⁻ θ, f (F (x, θ)) ∂ν := by
  rw [ker_apply hF, lintegral_map hf (show Measurable fun θ => F (x, θ) from hF.comp measurable_prodMk_left)]

theorem integral_ker (hF : Measurable F) {f : Y → ℝ} (hf : Measurable f) (x : X) :
    ∫ y, f y ∂ker ν F x = ∫ θ, f (F (x, θ)) ∂ν := by
  rw [ker_apply hF, integral_map (show Measurable fun θ => F (x, θ) from hF.comp measurable_prodMk_left).aemeasurable
    hf.aestronglyMeasurable]

/-- Exchange of the two ends of a move, with the weight `exp (-W)`. -/
structure Rev (pr : Measure X) (ν : Measure Θ) (F : X × Θ → X) (W : X × Θ → ℝ) : Prop where
  mF : Measurable F
  mW : Measurable W
  sym : ∀ G : X × X → ℝ≥0∞, Measurable G →
    ∫⁻ p, G (p.1, F p) * ENNReal.ofReal (exp (-W p)) ∂(pr.prod ν) = ∫⁻ p, G (F p, p.1) ∂(pr.prod ν)

/-- The density of `π T`. -/
noncomputable def dn (ν : Measure Θ) (W : X × Θ → ℝ) (x : X) : ℝ := ∫ θ, exp (-W (x, θ)) ∂ν

/-- The adjoint of `T`. -/
noncomputable def adj (ν : Measure Θ) (F : X × Θ → X) (W : X × Θ → ℝ) (a : X → ℝ) (x : X) : ℝ :=
  ∫ θ, a (F (x, θ)) * exp (-W (x, θ)) ∂ν

variable {pr : Measure X} [IsProbabilityMeasure pr] {F : X × Θ → X} {W : X × Θ → ℝ}

theorem Rev.integral (h : Rev pr ν F W) {G : X × X → ℝ} (mG : Measurable G) :
    (Integrable (fun p => G (p.1, F p) * exp (-W p)) (pr.prod ν) ↔ Integrable (fun p => G (F p, p.1)) (pr.prod ν)) ∧
      ∫ p, G (p.1, F p) * exp (-W p) ∂(pr.prod ν) = ∫ p, G (F p, p.1) ∂(pr.prod ν) := by
  have mF := h.mF
  have mW := h.mW
  have m1 : Measurable fun p : X × Θ => (p.1, F p) := measurable_fst.prodMk mF
  have m2 : Measurable fun p : X × Θ => (F p, p.1) := mF.prodMk measurable_fst
  have md : Measurable fun p : X × Θ => exp (-W p).toNNReal := by fun_prop
  have md' : Measurable fun p : X × Θ => (exp (-W p)).toNNReal := by fun_prop
  have me : Measurable fun p : X × Θ => ENNReal.ofReal (exp (-W p)) := by fun_prop
  have key : ((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)).map (fun p : X × Θ => (p.1, F p)) =
      (pr.prod ν).map fun p : X × Θ => (F p, p.1) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m1, lintegral_map hf m2, ← h.sym f hf]
    have := lintegral_withDensity_eq_lintegral_mul (pr.prod ν) me (hf.comp m1)
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · refine lintegral_congr fun p => ?_
      simp only [Pi.mul_apply, Function.comp]; ring
  have a1 : Integrable G ((pr.prod ν).map fun p : X × Θ => (F p, p.1)) ↔
      Integrable (fun p => G (F p, p.1)) (pr.prod ν) := integrable_map_measure mG.aestronglyMeasurable m2.aemeasurable
  have a2 : Integrable G (((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)).map (fun p : X × Θ => (p.1, F p))) ↔
      Integrable (fun p => G (p.1, F p)) ((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)) :=
    integrable_map_measure mG.aestronglyMeasurable m1.aemeasurable
  have a3 := integrable_withDensity_iff_integrable_smul (μ := pr.prod ν) md' (g := fun p : X × Θ => G (p.1, F p))
  have e3 : (fun p : X × Θ => (exp (-W p)).toNNReal • G (p.1, F p)) = fun p => G (p.1, F p) * exp (-W p) := by
    funext p
    rw [NNReal.smul_def, Real.coe_toNNReal _ (exp_pos _).le, smul_eq_mul, mul_comm]
  rw [e3] at a3
  refine ⟨by rw [← a3, ← a2, key, a1], ?_⟩
  have b1 : ∫ y, G y ∂((pr.prod ν).map fun p : X × Θ => (F p, p.1)) = ∫ p, G (F p, p.1) ∂(pr.prod ν) :=
    integral_map m2.aemeasurable mG.aestronglyMeasurable
  have b2 : ∫ y, G y ∂(((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)).map (fun p : X × Θ => (p.1, F p))) =
      ∫ p, G (p.1, F p) ∂((pr.prod ν).withDensity fun p => ((exp (-W p)).toNNReal : ℝ≥0∞)) :=
    integral_map m1.aemeasurable mG.aestronglyMeasurable
  rw [← b1, ← key, b2, integral_withDensity_eq_integral_smul md', e3]

variable {V : X → ℝ}

/-- The two identities that the bias theorem needs. -/
theorem Rev.pairing (h : Rev pr ν F W) (mV : Measurable V) (V1 : ∀ z, 1 ≤ V z)
    (iVV : Integrable (fun p : X × Θ => V p.1 * V (F p)) (pr.prod ν)) {a : X → ℝ} (ma : Measurable a) {A : ℝ} (ha : ∀ z, |a z| ≤ A * V z)
    {G : X → ℝ} (mG : Measurable G) {B : ℝ} (hG : ∀ z, |G z| ≤ B * V z) :
    (Integrable (fun z => dn ν W z * G z) pr ∧ ∫ z, ∫ y, G y ∂ker ν F z ∂pr = ∫ z, dn ν W z * G z ∂pr) ∧
    (Integrable (fun z => a z * ∫ y, G y ∂ker ν F z) pr ∧ Integrable (fun z => adj ν F W a z * G z) pr ∧
      ∫ z, a z * ∫ y, G y ∂ker ν F z ∂pr = ∫ z, adj ν F W a z * G z ∂pr) := by
  have mF := h.mF
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (V1 z)
  have ne : ∀ {A : ℝ} {f : X → ℝ}, (∀ z, |f z| ≤ A * V z) → ∀ z : X, 0 ≤ A := fun h z =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h z)) (zero_lt_one.trans_le (V1 z))
  have iV : Integrable (fun p : X × Θ => V (F p)) (pr.prod ν) := by
    refine iVV.mono' (mV.comp mF).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (V0 _)]; exact le_mul_of_one_le_left (V0 _) (V1 _)
  have iG : Integrable (fun p : X × Θ => G (F p)) (pr.prod ν) := by
    refine (iV.const_mul B).mono' (mG.comp mF).aestronglyMeasurable (.of_forall fun p => hG _)
  have iaG : Integrable (fun p : X × Θ => G (F p) * a p.1) (pr.prod ν) := by
    refine (iVV.const_mul (B * A)).mono' ((mG.comp mF).mul (ma.comp measurable_fst)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ (B * V (F p)) * (A * V p.1) :=
          mul_le_mul (hG _) (ha _) (abs_nonneg _) (mul_nonneg (ne hG p.1) (V0 _))
      _ = _ := by ring
  obtain ⟨r1, r2⟩ := h.integral (G := fun q => G q.1) (mG.comp measurable_fst)
  obtain ⟨s1, s2⟩ := h.integral (G := fun q => G q.1 * a q.2) ((mG.comp measurable_fst).mul (ma.comp measurable_snd))
  have j1 := r1.mpr iG
  have j2 := s1.mpr iaG
  have e1 : ∀ z, ∫ θ, G z * exp (-W (z, θ)) ∂ν = dn ν W z * G z := fun z => by rw [integral_const_mul, dn, mul_comm]
  have e2 : ∀ z, ∫ θ, G z * a (F (z, θ)) * exp (-W (z, θ)) ∂ν = adj ν F W a z * G z := fun z => by
    simp only [mul_assoc]; rw [integral_const_mul, adj, mul_comm]
  have e3 : ∀ z, ∫ θ, G (F (z, θ)) * a z ∂ν = a z * ∫ y, G y ∂ker ν F z := fun z => by
    rw [integral_mul_const, integral_ker mF mG, mul_comm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := j1.integral_prod_left; simpa only [e1] using this
  · simp only [integral_ker mF mG]
    rw [← integral_prod _ iG, ← r2, integral_prod _ j1]
    simp only [e1]
  · have := iaG.integral_prod_left; simpa only [e3] using this
  · have := j2.integral_prod_left; simpa only [e2] using this
  · simp only [← e3]
    rw [← integral_prod _ iaG, ← s2, integral_prod _ j2]
    simp only [e2]

end abstract_part

/-! ### The trajectory and the flow map -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The target law `e^{-L} dx`. -/
noncomputable def pos (L : E → ℝ) : Measure E := (volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))

variable {B : Type*} [MeasurableSpace B] {L : E → ℝ} {g : B → E → E}

/-- The end of a trajectory with the batches `θ.2`, from `x` with the velocity `θ.1`. -/
noncomputable def endp (g : B → E → E) (T : List Sub) (K : ℕ) (p : E × (Dir E × (Fin K → B))) : E :=
  (run g (moves T p.2.2) (p.1, p.2.1)).1

/-- The energy error of this trajectory. -/
noncomputable def eerr (L : E → ℝ) (g : B → E → E) (T : List Sub) (K : ℕ) (p : E × (Dir E × (Fin K → B))) : ℝ :=
  energy L g (moves T p.2.2) (p.1, p.2.1)

theorem rho_eq (L : E → ℝ) : rho L = (pos L).prod (unif E) := rfl

theorem lint_assoc {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (a : Measure X) (b : Measure Y)
    (c : Measure Z) [SFinite a] [SFinite b] [SFinite c] {f : X × (Y × Z) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(a.prod (b.prod c)) = ∫⁻ ω, ∫⁻ z : X × Y, f (z.1, (z.2, ω)) ∂(a.prod b) ∂c := by
  have pa : MeasurePreserving (MeasurableEquiv.prodAssoc : (X × Y) × Z ≃ᵐ X × (Y × Z)) ((a.prod b).prod c) (a.prod (b.prod c)) :=
    measurePreserving_prodAssoc a b c
  rw [← pa.lintegral_comp hf]
  exact lintegral_prod_symm' (μ := a.prod b) (ν := c) _ (hf.comp pa.measurable)

theorem key_run (hL : Measurable L) (hg : Measurable fun p : E × B => g p.2 p.1) {T : List Sub} (hT : T.reverse = T) (K : ℕ)
    {G : E × E → ℝ≥0∞} (mG : Measurable G) (ω : Fin K → B) :
    ∫⁻ z : Phase E, G (z.1, (run g (moves T ω) z).1) * ENNReal.ofReal (exp (-energy L g (moves T ω) z)) ∂rho L =
      ∫⁻ z : Phase E, G ((run g (moves T (ω ∘ Fin.rev)) z).1, z.1) ∂rho L := by
  have mr := (measurable_run' hg (moves T (ω ∘ Fin.rev))).1
  let f₂ : Phase E → ℝ≥0∞ := fun z => G ((run g (moves T (ω ∘ Fin.rev)) z).1, z.1)
  have mf₂ : Measurable f₂ := mG.comp ((measurable_fst.comp mr).prodMk measurable_fst)
  have e := lintegral_energy hg hL (moves T ω) (f := fun z => f₂ (flip z)) (mf₂.comp measurable_flip)
  rw [(flip_rho (L := L)).lintegral_comp mf₂] at e
  rw [← e]
  refine lintegral_congr fun z => ?_
  simp only [f₂]
  rw [moves_rev hT, run_reverse]
  rfl

theorem meas_run (hL : Measurable L) (hg : Measurable fun p : E × B => g p.2 p.1) (T : List Sub) (K : ℕ) :
    Measurable (endp g T K) ∧ Measurable (eerr L g T K) := by
  obtain ⟨m1, m2⟩ := measurable_moves hg T K
  have ma : Measurable fun p : E × (Dir E × (Fin K → B)) => (((p.1, p.2.1) : Phase E), p.2.2) := by fun_prop
  have m3 : Measurable fun p : Phase E × (Fin K → B) => energy L g (moves T p.2) p.1 :=
    ((hL.comp (measurable_fst.comp m1)).sub (hL.comp (measurable_fst.comp measurable_fst))).add (m2.const_mul _)
  have e1 : endp g T K = (fun p : Phase E × (Fin K → B) => (run g (moves T p.2) p.1).1) ∘
      fun p : E × (Dir E × (Fin K → B)) => (((p.1, p.2.1) : Phase E), p.2.2) := rfl
  have e2 : eerr L g T K = (fun p : Phase E × (Fin K → B) => energy L g (moves T p.2) p.1) ∘
      fun p : E × (Dir E × (Fin K → B)) => (((p.1, p.2.1) : Phase E), p.2.2) := rfl
  rw [e1, e2]
  exact ⟨(measurable_fst.comp m1).comp ma, m3.comp ma⟩

theorem rev_run [Nontrivial E] [IsProbabilityMeasure (pos L)] (hL : Measurable L) (hg : Measurable fun p : E × B => g p.2 p.1) {T : List Sub}
    (hT : T.reverse = T) (K : ℕ) {Q : Measure (Fin K → B)} [IsProbabilityMeasure Q]
    (hQ : MeasurePreserving (fun ω : Fin K → B => ω ∘ Fin.rev) Q Q) :
    Rev (pos L) ((unif E).prod Q) (endp g T K) (eerr L g T K) := by
  obtain ⟨m1, m2⟩ := measurable_moves hg T K
  obtain ⟨mF, mW⟩ := meas_run hL hg T K
  refine ⟨mF, mW, fun G mG => ?_⟩
  have mE : Measurable fun p : E × (Dir E × (Fin K → B)) => ENNReal.ofReal (exp (-eerr L g T K p)) := by fun_prop
  have h1 : Measurable fun p : E × (Dir E × (Fin K → B)) => G (p.1, endp g T K p) * ENNReal.ofReal (exp (-eerr L g T K p)) :=
    (mG.comp (measurable_fst.prodMk mF)).mul mE
  have h2 : Measurable fun p : E × (Dir E × (Fin K → B)) => G (endp g T K p, p.1) := mG.comp (mF.prodMk measurable_fst)
  rw [lint_assoc _ _ _ h1, lint_assoc _ _ _ h2, ← rho_eq]
  have hm : Measurable fun ω : Fin K → B => ∫⁻ z : Phase E, G ((run g (moves T ω) z).1, z.1) ∂rho L := by
    have : Measurable fun q : (Fin K → B) × Phase E => G ((run g (moves T q.1) q.2).1, q.2.1) :=
      mG.comp ((measurable_fst.comp (m1.comp measurable_swap)).prodMk (measurable_fst.comp measurable_snd))
    rw [rho_eq]
    exact this.lintegral_prod_right'
  have e := hQ.lintegral_comp hm
  refine Eq.trans ?_ e
  exact lintegral_congr fun ω => key_run hL hg hT K mG ω

/-- The end of the flow map from `x` with the velocity `u`. -/
noncomputable def fend (F : E → E) (S : ℝ) (p : E × Dir E) : E := (FlowMap.flow F S p).1

theorem rev_flow {s : E → E} (h : FlowInvariance.Score L s) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) :
    Rev (pos L) (unif E) (fend (fun x => (cod E : ℝ)⁻¹ • s x) S) fun _ => 0 := by
  obtain ⟨F, hF⟩ : ∃ F : E → E, F = fun x => (cod E : ℝ)⁻¹ • s x := ⟨_, rfl⟩
  have lF : LocallyLipschitz F := by
    rw [hF]; exact (LipschitzWith.locallyLipschitz (lipschitzWith_smul (cod E : ℝ)⁻¹)).comp h.lip
  have pr := FlowInvariance.flow_target h hD S
  rw [← hF] at pr ⊢
  have mfl := FlowMap.measurable_flow_right lF S
  have mF : Measurable (fend F S) := measurable_fst.comp mfl
  refine ⟨mF, measurable_const, fun G mG => ?_⟩
  simp only [neg_zero, exp_zero, ENNReal.ofReal_one, mul_one]
  let f₂ : Phase E → ℝ≥0∞ := fun z => G ((FlowMap.flow F S z).1, z.1)
  have mf₂ : Measurable f₂ := mG.comp ((measurable_fst.comp mfl).prodMk measurable_fst)
  have e := pr.lintegral_comp (mf₂.comp measurable_flip)
  have e' := (flip_rho (L := L)).lintegral_comp mf₂
  change ∫⁻ z : Phase E, G (z.1, (FlowMap.flow F S z).1) ∂rho L = ∫⁻ z, f₂ z ∂rho L
  rw [← e']
  refine Eq.trans ?_ e
  refine lintegral_congr fun z => ?_
  simp only [f₂, Function.comp]
  rw [FlowMap.flow_flip_flow lF]
  rfl

end RTS.BiasKernel
