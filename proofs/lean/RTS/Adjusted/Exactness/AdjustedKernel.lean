import RTS.Basics.Metropolis.PairedMapsExactness
import RTS.Adjusted.Exactness.ExactnessInstances

/-!
# The adjusted chain as a Markov kernel (paper: `thm:exactness`, `thm:general`(i))

`adjusted h` draws `ω`, moves `z` to `Ψ_ω z` with probability `min {1, e^{-W}}` and to `R z` otherwise. `staying h` moves to
`R Ψ_ω z` with the same probability and stays at `z` otherwise. `Exact` states the conditions (T), (M), (Pair) and (N) with
a density and a Jacobian, and `Exact.paired` derives the change of variables with the factor `e^{-W}` from them.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.ExactChain

variable {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B]

/-! ### Kernels that choose between two maps -/

/-- Move to `f y` with probability `a y` and to `g y` otherwise. -/
noncomputable def pick {Y : Type*} [MeasurableSpace Y] (a : Y → ℝ≥0∞) (f g : Y → Z) (ha : Measurable a) (hf : Measurable f)
    (hg : Measurable g) : Kernel Y Z where
  toFun y := a y • dirac (f y) + (1 - a y) • dirac (g y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact (ha.mul ((measurable_one.indicator hs).comp hf)).add
      ((measurable_const.sub ha).mul ((measurable_one.indicator hs).comp hg))

section Pick
variable {Y : Type*} [MeasurableSpace Y] {a : Y → ℝ≥0∞} {f g : Y → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)

theorem lintegral_pick {G : Z → ℝ≥0∞} (hG : Measurable G) (y : Y) :
    ∫⁻ z, G z ∂pick a f g ha hf hg y = a y * G (f y) + (1 - a y) * G (g y) := by
  change ∫⁻ z, G z ∂(a y • dirac (f y) + (1 - a y) • dirac (g y)) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hG, lintegral_dirac' _ hG]
  rfl

theorem markov_pick (a1 : ∀ y, a y ≤ 1) : IsMarkovKernel (pick a f g ha hf hg) :=
  ⟨fun y => ⟨by
    have := lintegral_pick ha hf hg (G := fun _ => 1) measurable_const y
    rw [lintegral_one] at this
    rw [this, mul_one, mul_one, add_tsub_cancel_of_le (a1 y)]⟩⟩
end Pick

/-- Draw `ω` from `Ξ` afresh and choose. -/
noncomputable def draw (Ξ : Measure B) (a : Z × B → ℝ≥0∞) (f g : Z × B → Z) (ha : Measurable a) (hf : Measurable f)
    (hg : Measurable g) : Kernel Z Z := pick a f g ha hf hg ∘ₖ (Kernel.id ×ₖ Kernel.const Z Ξ)

variable {Ξ : Measure B} [IsProbabilityMeasure Ξ]

theorem lintegral_draw {a : Z × B → ℝ≥0∞} {f g : Z × B → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)
    {G : Z → ℝ≥0∞} (hG : Measurable G) (z : Z) :
    ∫⁻ z', G z' ∂draw Ξ a f g ha hf hg z = ∫⁻ ω, (a (z, ω) * G (f (z, ω)) + (1 - a (z, ω)) * G (g (z, ω))) ∂Ξ := by
  have m : Measurable fun p : Z × B => a p * G (f p) + (1 - a p) * G (g p) :=
    (ha.mul (hG.comp hf)).add ((measurable_const.sub ha).mul (hG.comp hg))
  rw [draw, Kernel.lintegral_comp _ _ _ hG]
  simp only [lintegral_pick ha hf hg hG]
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, lintegral_prod _ m.aemeasurable]
  exact lintegral_dirac' _ m.lintegral_prod_right'

theorem markov_draw {a : Z × B → ℝ≥0∞} {f g : Z × B → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)
    (a1 : ∀ y, a y ≤ 1) : IsMarkovKernel (draw Ξ a f g ha hf hg) := by
  have := markov_pick ha hf hg a1
  unfold draw; infer_instance

theorem lintegral_joint {a : Z × B → ℝ≥0∞} {f g : Z × B → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g)
    (a1 : ∀ y, a y ≤ 1) {ρ : Measure Z} [IsProbabilityMeasure ρ] {H : Z × Z → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H p ∂(ρ ⊗ₘ draw Ξ a f g ha hf hg) = ∫⁻ p, (a p * H (p.1, f p) + (1 - a p) * H (p.1, g p)) ∂(ρ.prod Ξ) := by
  have := markov_draw (Ξ := Ξ) ha hf hg a1
  have m : Measurable fun p : Z × B => a p * H (p.1, f p) + (1 - a p) * H (p.1, g p) :=
    (ha.mul (hH.comp (measurable_fst.prodMk hf))).add ((measurable_const.sub ha).mul (hH.comp (measurable_fst.prodMk hg)))
  rw [Measure.lintegral_compProd hH, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact lintegral_draw ha hf hg (hH.comp measurable_prodMk_left) z

/-! ### The two chains of a reversal-paired family -/

variable {ρ : Measure Z} [IsProbabilityMeasure ρ] {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B} {V : B → Z → ℝ}

/-- `P` of `thm:exactness` and `thm:general`(i): to `Ψ_ω z` with probability `min {1, e^{-W}}`, else to `R z`. -/
noncomputable def adjusted (h : Paired ρ Ξ Ψ R ι V) : Kernel Z Z :=
  draw Ξ (acc fun p : Z × B => V p.2 p.1) (fun p => Ψ p.2 p.1) (fun p => R p.1) (measurable_acc h.measW) h.measΨ
    (h.flipρ.measurable.comp measurable_fst)

/-- To `R Ψ_ω z` with the same probability, else stay at `z`. -/
noncomputable def staying (h : Paired ρ Ξ Ψ R ι V) : Kernel Z Z :=
  draw Ξ (acc fun p : Z × B => V p.2 p.1) (fun p => R (Ψ p.2 p.1)) Prod.fst (measurable_acc h.measW)
    (h.flipρ.measurable.comp h.measΨ) measurable_fst

theorem markov_adjusted (h : Paired ρ Ξ Ψ R ι V) : IsMarkovKernel (adjusted h) := markov_draw _ _ _ fun p => acc_le_one p
theorem markov_staying (h : Paired ρ Ξ Ψ R ι V) : IsMarkovKernel (staying h) := markov_draw _ _ _ fun p => acc_le_one p

/-- `P` preserves `ρ`. -/
theorem invariant (h : Paired ρ Ξ Ψ R ι V) : (adjusted h).Invariant ρ := by
  have := markov_adjusted h
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind (adjusted h).aemeasurable hg.aemeasurable, ← batch_chain_invariant h hg]
  have ha := measurable_acc h.measW
  have m : Measurable fun p : Z × B => acc (fun p : Z × B => V p.2 p.1) p * g (Ψ p.2 p.1) +
      (1 - acc (fun p : Z × B => V p.2 p.1) p) * g (R p.1) :=
    (ha.mul (hg.comp h.measΨ)).add ((measurable_const.sub ha).mul (hg.comp (h.flipρ.measurable.comp measurable_fst)))
  rw [lintegral_prod _ m.aemeasurable]
  exact lintegral_congr fun z => lintegral_draw _ _ _ hg z

/-- Every number of steps preserves `ρ`. -/
theorem iterate_invariant (h : Paired ρ Ξ Ψ R ι V) (n : ℕ) : (adjusted h ^ n).Invariant ρ := by
  induction n with
  | zero => rw [pow_zero]; exact Measure.id_comp
  | succ n ih => rw [pow_succ]; exact ih.comp (invariant h)

/-- `ρ(dz) P(z, dz') = ρ(dz') P(R z', d(R z))`. -/
theorem skew (h : Paired ρ Ξ Ψ R ι V) : (ρ ⊗ₘ adjusted h).map (fun p => (R p.2, R p.1)) = ρ ⊗ₘ adjusted h := by
  have mR := h.flipρ.measurable
  have mF : Measurable fun p : Z × Z => (R p.2, R p.1) := (mR.comp measurable_snd).prodMk (mR.comp measurable_fst)
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  have hF : Measurable fun p : Z × Z => H (R p.2, R p.1) := hH.comp mF
  rw [lintegral_map hH mF, adjusted, lintegral_joint _ _ _ (fun p => acc_le_one p) hF,
    lintegral_joint _ _ _ (fun p => acc_le_one p) hH]
  exact (batch_chain_skew h hH).symm

/-- The chain that stays after a rejection is reversible. -/
theorem staying_reversible (h : Paired ρ Ξ Ψ R ι V) : (staying h).IsReversible ρ := by
  have := markov_staying h
  have key : ∀ S T, MeasurableSet S → MeasurableSet T → ∫⁻ z in S, staying h z T ∂ρ =
      ∫⁻ p, S.indicator 1 p.1 * T.indicator 1 p.2 ∂(ρ ⊗ₘ staying h) := fun S T hS hT => by
    have hg : Measurable fun z : Z × Z => (S.indicator 1 z.1 * T.indicator 1 z.2 : ℝ≥0∞) :=
      ((measurable_one.indicator hS).comp measurable_fst).mul ((measurable_one.indicator hT).comp measurable_snd)
    rw [Measure.lintegral_compProd hg, ← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    have := lintegral_const_mul (μ := staying h x) (S.indicator 1 x) (measurable_one.indicator hT (β := ℝ≥0∞))
    refine Eq.trans ?_ this.symm
    rw [lintegral_indicator_one hT]
    by_cases h : x ∈ S <;> simp [h]
  intro S T hS hT
  have mI : ∀ {S : Set Z}, MeasurableSet S → Measurable (S.indicator (1 : Z → ℝ≥0∞)) := fun h => measurable_one.indicator h
  have m1 : ∀ {S T : Set Z}, MeasurableSet S → MeasurableSet T → Measurable fun p : Z × Z =>
      (S.indicator 1 p.1 * T.indicator 1 p.2 : ℝ≥0∞) := fun hS hT =>
    ((mI hS).comp measurable_fst).mul ((mI hT).comp measurable_snd)
  rw [key S T hS hT, key T S hT hS, staying, lintegral_joint _ _ _ (fun p => acc_le_one p) (m1 hS hT),
    lintegral_joint _ _ _ (fun p => acc_le_one p) (m1 hT hS)]
  refine (batch_stay_reversible h (m1 hS hT)).trans (lintegral_congr fun p => ?_)
  simp only [mul_comm (S.indicator (1 : Z → ℝ≥0∞) _)]

/-! ### The conditions of `thm:exactness` -/

/-- (T): a density `p > 0` relative to `m`, which the flip preserves. (M): maps with the Jacobian `J > 0`, jointly measurable.
(Pair): `R Ψ_{ιω} R` is the inverse of `Ψ_ω` and the Jacobians multiply to one. (N): `ι` preserves `Ξ`. -/
structure Exact (m : Measure Z) (p : Z → ℝ) (Ξ : Measure B) (Ψ : B → Z → Z) (J : B → Z → ℝ) (R : Z → Z) (ι : B → B) : Prop where
  measp : Measurable p
  pos : ∀ z, 0 < p z
  measΨ : Measurable fun q : Z × B => Ψ q.2 q.1
  measJ : Measurable fun q : Z × B => J q.2 q.1
  jpos : ∀ ω z, 0 < J ω z
  jac : ∀ ω, ∀ f : Z → ℝ≥0∞, Measurable f → ∫⁻ z, f (Ψ ω z) * ENNReal.ofReal (J ω z) ∂m = ∫⁻ z, f z ∂m
  flip : ∀ z, R (R z) = z
  flipm : MeasurePreserving R m m
  flipp : ∀ z, p (R z) = p z
  ι_invol : ∀ ω, ι (ι ω) = ω
  ιΞ : MeasurePreserving ι Ξ Ξ
  inverse : ∀ ω z, R (Ψ (ι ω) (R (Ψ ω z))) = z
  jj : ∀ ω z, J (ι ω) (R (Ψ ω z)) * J ω z = 1

variable {m : Measure Z} {p : Z → ℝ} {J : B → Z → ℝ}

omit [IsProbabilityMeasure Ξ] in
/-- Every trajectory map is a bijection with the measurable inverse `R Ψ_{ιω} R`. -/
theorem Exact.bijective (h : Exact m p Ξ Ψ J R ι) (ω : B) : Function.Bijective (Ψ ω) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z => R (Ψ (ι ω) (R z)), h.inverse ω, fun z => ?_⟩
  have := congrArg R (h.inverse (ι ω) (R z))
  rwa [h.flip, h.ι_invol, h.flip] at this

omit [IsProbabilityMeasure Ξ] in
/-- The conditions with a density and a Jacobian give the conditions of the general theorem, with
`W = -log (p(Ψ_ω z) J_ω(z) / p(z))`. -/
theorem Exact.paired (h : Exact m p Ξ Ψ J R ι) :
    Paired (m.withDensity fun z => ENNReal.ofReal (p z)) Ξ Ψ R ι fun ω z => -log (p (Ψ ω z) * J ω z / p z) where
  measΨ := h.measΨ
  measW := (((h.measp.comp h.measΨ).mul h.measJ).div (h.measp.comp measurable_fst)).log.neg
  flip := h.flip
  flipρ := by
    refine ⟨h.flipm.measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
    have mp := h.measp.ennreal_ofReal
    have hR : Measurable fun z => f (R z) := hf.comp h.flipm.measurable
    rw [lintegral_map hf h.flipm.measurable, lintegral_withDensity_eq_lintegral_mul _ mp hf,
      lintegral_withDensity_eq_lintegral_mul _ mp hR, ← h.flipm.lintegral_comp (mp.mul hf)]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, Function.comp_apply, h.flipp]
  ι_invol := h.ι_invol
  ιΞ := h.ιΞ
  pair ω z := by have := congrArg R (h.inverse ω z); rwa [h.flip] at this
  odd ω z := by
    have e : Ψ (ι ω) (R (Ψ ω z)) = R z := by have := congrArg R (h.inverse ω z); rwa [h.flip] at this
    have h1 := (h.pos z).ne'
    have h2 := (h.pos (Ψ ω z)).ne'
    have h3 := (h.jpos ω z).ne'
    have h4 : J (ι ω) (R (Ψ ω z)) = (J ω z)⁻¹ := eq_inv_of_mul_eq_one_left (h.jj ω z)
    rw [e, h.flipp, h.flipp, h4, neg_neg, ← log_inv]
    congr 1; field_simp
  cov ω f hf := by
    have mp := h.measp.ennreal_ofReal
    have mΨ : Measurable (Ψ ω) := h.measΨ.comp (measurable_id.prodMk measurable_const)
    have mJ : Measurable (J ω) := h.measJ.comp (measurable_id.prodMk measurable_const)
    have mW : Measurable fun z => ENNReal.ofReal (exp (- -log (p (Ψ ω z) * J ω z / p z))) :=
      (measurable_exp.comp ((((h.measp.comp mΨ).mul mJ).div h.measp).log.neg.neg)).ennreal_ofReal
    have mF : Measurable fun z => f (Ψ ω z) * ENNReal.ofReal (exp (- -log (p (Ψ ω z) * J ω z / p z))) := (hf.comp mΨ).mul mW
    rw [lintegral_withDensity_eq_lintegral_mul _ mp hf, lintegral_withDensity_eq_lintegral_mul _ mp mF, ← h.jac ω _ (mp.mul hf)]
    refine lintegral_congr fun z => ?_
    have q0 : 0 < p (Ψ ω z) * J ω z / p z := div_pos (mul_pos (h.pos _) (h.jpos _ _)) (h.pos _)
    simp only [Pi.mul_apply, Function.comp_apply, neg_neg]
    rw [exp_log q0]
    have : ENNReal.ofReal (p z) * ENNReal.ofReal (p (Ψ ω z) * J ω z / p z) =
        ENNReal.ofReal (p (Ψ ω z)) * ENNReal.ofReal (J ω z) := by
      rw [← ENNReal.ofReal_mul (h.pos z).le, ← ENNReal.ofReal_mul (h.pos _).le]
      congr 1; field_simp [(h.pos z).ne']
    calc _ = f (Ψ ω z) * (ENNReal.ofReal (p z) * ENNReal.ofReal (p (Ψ ω z) * J ω z / p z)) := by ring
      _ = _ := by rw [this]; ring

/-- For the density `e^{-L}` this is `W = L(x') - L(x) - log J`. -/
theorem energy_eq {l l' j : ℝ} (hj : 0 < j) : -log (exp (-l') * j / exp (-l)) = l' - l - log j := by
  rw [log_div (by positivity) (exp_pos _).ne', log_mul (exp_pos _).ne' hj.ne', log_exp, log_exp]; ring

/-! ### The ray tracer -/

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {g : B → E → E} {L : E → ℝ}

/-- `thm:exactness`, last claim: with any measurable kick field, a palindromic list of drifts and kicks with one batch for each
satisfies (M) and (Pair), with `J = ∏ Z_k^{-(D-1)}`. -/
theorem ray (hg : Measurable fun p : E × B => g p.2 p.1) (hL : Measurable L) {n : ℕ} {s : Fin n → Sub}
    (hs : ∀ i, s (Fin.rev i) = s i) {Ξ : Measure (Fin n → B)}
    (hΞ : MeasurePreserving (fun ω : Fin n → B => ω ∘ Fin.rev) Ξ Ξ) :
    Exact (volume.prod (unif E)) (fun z : Phase E => exp (-L z.1)) Ξ (fun ω => Sampler.run g (List.ofFn fun i => (s i, ω i)))
      (fun ω z => exp (-(cod E * tot g (List.ofFn fun i => (s i, ω i)) z))) Sampler.flip fun ω => ω ∘ Fin.rev := by
  have P := ray_paired hg hL hs hΞ
  have rev : ∀ ω : Fin n → B, (List.ofFn fun i => (s i, (ω ∘ Fin.rev) i)) = (List.ofFn fun i => (s i, ω i)).reverse := by
    intro ω
    have e : (fun i => (s i, (ω ∘ Fin.rev) i)) = (fun i => (s i, ω i)) ∘ Fin.rev := by funext i; simp [hs]
    rw [e]
    apply List.ext_getElem <;> simp [Fin.rev]
    intro i h1
    have : n - (i + 1) = n - 1 - i := by omega
    simp [this]
  have mt : Measurable fun q : Phase E × (Fin n → B) => (cod E : ℝ) * tot g (List.ofFn fun i => (s i, q.2 i)) q.1 := by
    have e : (fun q : Phase E × (Fin n → B) => (cod E : ℝ) * tot g (List.ofFn fun i => (s i, q.2 i)) q.1) = fun q =>
        energy L g (List.ofFn fun i => (s i, q.2 i)) q.1 - (L (Sampler.run g (List.ofFn fun i => (s i, q.2 i)) q.1).1 - L q.1.1) := by
      funext q; rw [energy]; ring
    rw [e]
    exact P.measW.sub ((hL.comp (measurable_fst.comp P.measΨ)).sub (hL.comp (measurable_fst.comp measurable_fst)))
  exact
  { measp := measurable_exp.comp (hL.comp measurable_fst).neg
    pos := fun z => exp_pos _
    measΨ := P.measΨ
    measJ := measurable_exp.comp mt.neg
    jpos := fun ω z => exp_pos _
    jac := fun ω f hf => lintegral_run hg _ hf
    flip := flip_flip
    flipm := (MeasurePreserving.id _).prod unif_neg
    flipp := fun z => rfl
    ι_invol := P.ι_invol
    ιΞ := hΞ
    inverse := fun ω z => by
      have := P.pair ω z
      exact (congrArg Sampler.flip this).trans (flip_flip z)
    jj := fun ω z => by
      rw [rev, tot_reverse, ← exp_add]; simp }

end RTS.ExactChain
