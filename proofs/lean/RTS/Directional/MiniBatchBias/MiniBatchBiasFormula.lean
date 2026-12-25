import RTS.Directional.MiniBatchBias.ThirdOrderTerm

/-!
# The bias of the mini-batch step (paper: `thm:minibatch`)

The mean of the third-order term under the reference law `π ⊗ N(0, I)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.BiasFormula

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm

theorem noise_two {R β : Type*} [Ring R] [Algebra ℝ R] [Fintype β] (w : β → ℝ) (w1 : ∑ b, w b = 1) {B : R}
    {P E : β → R} (h0 : ∑ b, w b • P b = 0) :
    (∑ b, w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) + E b)) - (1 / 2 : ℝ) • (B * B) =
      ∑ b, w b • ((1 / 2 : ℝ) • (P b * P b) + E b) := by
  have c : (1 / 2 : ℝ) • (B * B) = ∑ b, w b • ((1 / 2 : ℝ) • (B * B)) := by rw [← sum_smul, w1, one_smul]
  have z : ∑ b, w b • ((1 / 2 : ℝ) • (B * P b + P b * B)) = 0 := by
    have : ∀ b, w b • ((1 / 2 : ℝ) • (B * P b + P b * B)) =
        (1 / 2 : ℝ) • (B * (w b • P b) + (w b • P b) * B) := fun b => by
      rw [mul_smul_comm, smul_mul_assoc]; module
    simp only [this]
    rw [← smul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, h0]; simp
  rw [c, ← sum_sub_distrib]
  have : ∀ b, w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) + E b) - w b • ((1 / 2 : ℝ) • (B * B)) =
      w b • ((1 / 2 : ℝ) • (P b * P b) + E b) + w b • ((1 / 2 : ℝ) • (B * P b + P b * B)) := fun b => by
    simp only [mul_add, add_mul]; module
  simp only [this]
  rw [sum_add_distrib, z, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : E × E → ℝ} {Γ : Set E} {Cv γ : ℝ}

/-- The refresh operator on test functions. -/
noncomputable def OO (Q : Quad V Cv) (Γ : Set E) (γ : ℝ) : Module.End ℝ (TS Q.nonneg Γ) :=
  γ • (∑ i, Dop (fld_const Q.nonneg (0, stdOrthonormalBasis ℝ E i)) *
    Dop (fld_const Q.nonneg (0, stdOrthonormalBasis ℝ E i))) + (-γ) • Dop (fld_vel Q)

theorem rep_gO (Q : Quad V Cv) (γ : ℝ) : Rep Q.nonneg Γ (gO γ) (OO Q Γ γ) := fun φ => funext fun z => by
  have := sum_TS (univ : Finset (Fin (Module.finrank ℝ E))) (fun _ => (1 : ℝ))
    (fun i => Dop (fld_const (Γ := Γ) Q.nonneg (0, stdOrthonormalBasis ℝ E i)) *
      Dop (fld_const Q.nonneg (0, stdOrthonormalBasis ℝ E i))) φ z
  simp only [one_smul] at this
  change γ • lap φ.1 z + (-γ) • along velF φ.1 z = γ • _ + (-γ) • along velF φ.1 z
  congr 2
  exact this.symm

theorem rep_O (Q : Quad V Cv) (γ : ℝ) : Rep3 Q.nonneg Γ (tO γ) (ex (OO Q Γ (γ / 2))) := by
  have r := rep_gO (Γ := Γ) Q (γ / 2)
  refine ⟨r, fun φ => funext fun z => ?_, fun φ => funext fun z => ?_⟩
  · change (1 / 2 : ℝ) • gO (γ / 2) (gO (γ / 2) φ.1) z = _
    rw [r, r]; rfl
  · change (1 / 6 : ℝ) • gO (γ / 2) (gO (γ / 2) (gO (γ / 2) φ.1)) z = _
    rw [r, r, r]; rfl

theorem along_zero {φ : E × E → ℝ} (z : E × E) : along (fun _ => (0 : E × E)) φ z = 0 := map_zero _

section unit
variable (ν : Measure Unit) [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] in
/-- A step with one label and no second-order field. -/
theorem rep_det {X : E × E → E × E} (hV : ∀ z, 0 ≤ V z) (hX : Fld V Γ X) :
    Rep3 hV Γ (q₁ ν (fun _ : Unit => X), q₂ ν (fun _ : Unit => X) (fun _ _ => 0),
      q₃ ν (fun _ : Unit => X) fun _ _ => 0) (ex (Dop hX)) := by
  have w : ν.real {()} = 1 := by
    have : ({()} : Set Unit) = Set.univ := by ext; simp
    rw [this, probReal_univ]
  refine ⟨fun φ => funext fun z => ?_, fun φ => funext fun z => ?_, fun φ => funext fun z => ?_⟩
  · simp only [q₁, Fintype.sum_unique]
    change ν.real {()} • _ = _
    rw [w, one_smul]; rfl
  · simp only [q₂, Fintype.sum_unique]
    change ν.real {()} • (_ + fderiv ℝ φ.1 z 0) = _
    rw [w, one_smul, map_zero, add_zero]; rfl
  · simp only [q₃, Fintype.sum_unique]
    change ν.real {()} • (_ + fderiv ℝ (along X φ.1) z 0) = _
    rw [w, one_smul, map_zero, add_zero]; rfl

end unit

/-- The coefficients of the full-gradient kick. -/
noncomputable def tF (s : E → E) : Tri E :=
  (q₁ (dirac ()) fun _ : Unit => kf s, q₂ (dirac ()) (fun _ : Unit => kf s) fun _ _ => 0,
    q₃ (dirac ()) (fun _ : Unit => kf s) fun _ _ => 0)

section noise
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {s : E → E} {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ}

/-- The generator on test functions. -/
noncomputable def LL (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) (γ : ℝ) : Module.End ℝ (TS Q.nonneg Γ) :=
  (2 : ℝ) • OO Q Γ (γ / 2) + (2 : ℝ) • Dop (fld_dr Q) + Dop (fld_kf Q.nonneg H)

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem gen_split (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (s : E → E) (γ : ℝ) (z : E × E) :
    gen s γ φ z = (2 : ℝ) • gO (γ / 2) φ z + (2 : ℝ) • along dr φ z + along (kf s) φ z := by
  have l : lap φ z = lapV φ z := by
    refine sum_congr rfl fun i _ => ?_
    change along (fun _ => _) (along (fun _ => _) φ) z = _
    rw [along_two h (SC.const hV _)]
    simp
  have e : ((z.2, s z.1 - γ • z.2) : E × E) = (2 : ℝ) • dr z + kf s z + (-γ) • velF z := by
    refine Prod.ext ?_ ?_
    · change z.2 = (2 : ℝ) • ((1 / 2 : ℝ) • z.2) + 0 + (-γ) • 0; module
    · change s z.1 - γ • z.2 = (2 : ℝ) • (0 : E) + s z.1 + (-γ) • z.2; module
  rw [gen, e, map_add, map_add, map_smul, map_smul, ← l, gO]
  simp only [along, smul_eq_mul]; ring

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem rep_gen (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) (γ : ℝ) :
    Rep Q.nonneg Γ (gen s γ) (LL Q H γ) := fun φ => funext fun z => by
  change _ = (2 : ℝ) • (OO Q Γ (γ / 2) φ).1 z + (2 : ℝ) • along dr φ.1 z + along (kf s) φ.1 z
  rw [← rep_gO Q (γ / 2) φ, gen_split Q.nonneg φ.2.1]

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem rep_full (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) :
    Rep3 Q.nonneg Γ (palF (tO γ) tA (tF s)) (pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q)))
      (ex (Dop (fld_kf Q.nonneg H)))) := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  have f := rep_det (dirac ()) Q.nonneg (fld_kf Q.nonneg H)
  exact (((o.tr a).tr f).tr a).tr o

theorem rep_step (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) :
    Rep3 Q.nonneg Γ (palF (tO γ) tA (tK s n S ν)) (pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q)))
      (Dop (fld_kf Q.nonneg H), K2 Q H, K3 Q H)) := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  exact (((o.tr a).tr (rep_kick Q H)).tr a).tr o

/-- The three coefficients of the step with noise. -/
theorem step_coeffs (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) (φ : TS Q.nonneg Γ) :
    (palF (tO γ) tA (tK s n S ν)).1 φ.1 = gen s γ φ.1 ∧
    (palF (tO γ) tA (tK s n S ν)).2.1 φ.1 =
      (((1 / 2 : ℝ) • (LL Q H γ * LL Q H γ) + NN Q H : Module.End ℝ (TS Q.nonneg Γ)) φ).1 ∧
    (palF (tO γ) tA (tK s n S ν)).2.2 φ.1 = (palF (tO γ) tA (tF s)).2.2 φ.1 +
      (((1 / 2 : ℝ) • (LL Q H γ * NN Q H + NN Q H * LL Q H γ) + TT Q H : Module.End ℝ (TS Q.nonneg Γ)) φ).1 := by
  obtain ⟨r1, r2, r3⟩ := rep_step (γ := γ) Q H
  obtain ⟨-, -, f3⟩ := rep_full (γ := γ) Q H
  refine ⟨?_, ?_, ?_⟩
  · rw [r1, pal_one, rep_gen Q H γ φ]; rfl
  · rw [r2, pal_two]; rfl
  · rw [r3, pal_three, f3]
    have := T1_eq Q H
    rw [NN] at this
    rw [this, add_assoc]; rfl

section integrals
variable [MeasurableSpace E] [BorelSpace E]

/-- The reference law `pr ⊗ N(0, I)`: smooth slow functions are integrable and `pr` has score `s`
in the sense of integration by parts on test functions. -/
structure Prd (V : E × E → ℝ) (Γ : Set E) (s : E → E) (pr : Measure E) : Prop where
  prob : IsProbabilityMeasure pr
  int : ∀ f : E × E → ℝ, SC V f → Integrable f (pr.prod (stdGaussian E))
  score : ∀ φ, Test V Γ φ → ∫ z, fderiv ℝ φ z (z.2, s z.1) ∂pr.prod (stdGaussian E) = 0

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- Integration by parts in the velocity at a fixed position. -/
theorem vel_ibp (Q : Quad V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (x e : E) :
    Integrable (fun v => ⟪v, e⟫ * ψ (x, v)) (stdGaussian E) ∧
    Integrable (fun v => dir (0, e) ψ (x, v)) (stdGaussian E) ∧
    ∫ v, ⟪v, e⟫ * ψ (x, v) ∂stdGaussian E = ∫ v, dir (0, e) ψ (x, v) ∂stdGaussian E := by
  have m : ∀ v, mv (x, 0) 0 1 v = (x, v) := fun v => by simp [mv]
  have s1 := SC_dir Q.nonneg (0, e) h
  have i0 := Um_int Q h.1.continuous h.slow' (x, 0) le_rfl zero_le_one zero_le_one le_rfl
  have i2 := Um_int Q s1.1.continuous s1.slow' (x, 0) le_rfl zero_le_one zero_le_one le_rfl
  obtain ⟨C, C0, hC⟩ := dom Q h.slow' (x, 0)
  simp only [m] at i0 i2
  have cx : Continuous fun v : E => ψ (x, v) := h.1.continuous.comp (by fun_prop)
  have i1 : Integrable (fun v => ⟪v, e⟫ * ψ (x, v)) (stdGaussian E) := by
    refine gauss_dom (c := 0) (d := ‖e‖ * C) ?_ le_rfl (by positivity) fun v => ?_
    · exact ((by fun_prop : Continuous fun v : E => ⟪v, e⟫).mul cx).measurable
    · have := hC 0 1 le_rfl zero_le_one zero_le_one le_rfl v
      rw [m] at this
      rw [abs_mul, zero_add]
      calc _ ≤ ‖v‖ * ‖e‖ * (C * exp (1 / 8 * ‖v‖ ^ 2)) := by gcongr; exact abs_real_inner_le_norm v e
        _ = _ := by ring
  have d : ∀ v, HasFDerivAt (fun v => ψ (x, v)) ((fderiv ℝ ψ (x, v)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    fun v => ((h.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp v (hasFDerivAt_prodMk_right x v)
  have fe : ∀ v, fderiv ℝ (fun v => ψ (x, v)) v e = dir (0, e) ψ (x, v) := fun v => by rw [(d v).fderiv]; rfl
  refine ⟨i1, i2, ?_⟩
  rw [gauss_ibp (fun v => (d v).differentiableAt) e i0 i1 (by simp only [fe]; exact i2)]
  simp only [fe]

variable {pr : Measure E}

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The refresh leaves the reference law invariant. -/
theorem int_gO (Q : Quad V Cv) (P : Prd V Γ s pr) {φ : E × E → ℝ} (h : SC V φ) (γ : ℝ) :
    ∫ z, gO γ φ z ∂pr.prod (stdGaussian E) = 0 := by
  have := P.prob
  have t := (test_gO Q (Γ := ∅) γ ⟨h, fun g hg => hg.elim⟩).1
  rw [integral_prod _ (P.int _ t)]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero E ℝ)
  let b := stdOrthonormalBasis ℝ E
  have a := fun i => vel_ibp Q (SC_dir Q.nonneg (0, b i) h) x (b i)
  have e : ∀ v, gO γ φ (x, v) = γ * ∑ i, dir (0, b i) (dir (0, b i) φ) (x, v) -
      γ * ∑ i, ⟪v, b i⟫ * dir (0, b i) φ (x, v) := fun v => by
    have q : velF (x, v) = ∑ i, ⟪b i, v⟫ • ((0 : E), b i) := by
      have := congrArg (ContinuousLinearMap.inr ℝ E E) (b.sum_repr' v)
      rw [_root_.map_sum] at this
      simp only [map_smul] at this
      exact this.symm
    have : along velF φ (x, v) = ∑ i, ⟪v, b i⟫ * dir (0, b i) φ (x, v) := by
      rw [along, q, _root_.map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, real_inner_comm]; rfl
    rw [gO, this, lap]; simp only [smul_eq_mul]; ring
  beta_reduce
  simp only [e]
  rw [integral_sub ((integrable_finsetSum _ fun i _ => (a i).2.1).const_mul γ)
    ((integrable_finsetSum _ fun i _ => (a i).1).const_mul γ), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => (a i).2.1, integral_finsetSum _ fun i _ => (a i).1,
    sum_congr rfl fun i _ => (a i).2.2, sub_self]

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
/-- The generator integrates to zero. -/
theorem int_gen (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R) {φ : E × E → ℝ}
    (h : Test V Γ φ) (γ : ℝ) : ∫ z, gen s γ φ z ∂pr.prod (stdGaussian E) = 0 := by
  have e1 : ∀ z, gen s γ φ z = fderiv ℝ φ z (z.2, s z.1) + gO γ φ z := fun z => by
    have q : ((z.2, s z.1) : E × E) = (2 : ℝ) • dr z + kf s z := by
      refine Prod.ext ?_ ?_
      · change z.2 = (2 : ℝ) • ((1 / 2 : ℝ) • z.2) + 0; module
      · change s z.1 = (2 : ℝ) • (0 : E) + s z.1; module
    rw [gen_split Q.nonneg h.1, q, map_add, map_smul]
    simp only [gO, along, smul_eq_mul]; ring
  simp only [e1]
  have t := (test_gO Q γ h).1
  have f : SC V fun z => fderiv ℝ φ z (z.2, s z.1) := by
    have : SC V fun z : E × E => ((z.2, s z.1) : E × E) := by
      have := ((fld_dr (Γ := Γ) Q).sc.smul 2).add (fld_kf Q.nonneg H).sc
      convert this using 2 with z
      refine Prod.ext ?_ ?_
      · change z.2 = (2 : ℝ) • ((1 / 2 : ℝ) • z.2) + 0; module
      · change s z.1 = (2 : ℝ) • (0 : E) + s z.1; module
    exact SC.app h.1.fderiv this
  rw [integral_add (P.int _ f) (P.int _ t), P.score φ h, int_gO Q P h.1, add_zero]

/-- The noise part of the second order integrates to zero: the damping balances the noise. -/
theorem int_NN (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R) (φ : TS Q.nonneg Γ) :
    ∫ z, (NN Q H φ).1 z ∂pr.prod (stdGaussian E) = 0 := by
  have := P.prob
  have ad : ∀ b, (Dop (fld_ka Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ)) =
      Dop (fld_kf Q.nonneg H) + Dop (fld_nf Q.nonneg H b) := fun b =>
    Dop_add _ _ _ fun z => by simp [ka, kf, nf]
  have froz : ∀ b z, along (nf n b) (along (nf n b) φ.1) z = dir (nf n b z) (dir (nf n b z) φ.1) z := by
    intro b z
    change _ = along (fun _ => nf n b z) (along (fun _ => nf n b z) φ.1) z
    rw [along_two φ.2.1 (fld_nf Q.nonneg H b).sc, along_two φ.2.1 (SC.const Q.nonneg _),
      fderiv_froz (fld_nf Q.nonneg H b).sc.1 fun t => ?_]
    · simp
    · obtain ⟨x, v⟩ := z; simp [nf]
  have e : ∀ z, (NN Q H φ).1 z = (1 / 2 : ℝ) * ∑ b, ν.real {b} *
      (dir (nf n b z) (dir (nf n b z) φ.1) z - ⟪z.2, n b z.1⟫ * dir (nf n b z) φ.1 z) := fun z => by
    let N : β → Module.End ℝ (TS Q.nonneg Γ) := fun b => Dop (fld_nf Q.nonneg H b)
    have k : NN Q H = ∑ b, ν.real {b} • ((1 / 2 : ℝ) • (N b * N b) + Dop (fld_kb Q H b)) := by
      simp only [NN, K2, ad]
      exact noise_two (R := Module.End ℝ (TS Q.nonneg Γ)) (fun b => ν.real {b}) w_sum (mean_nf Q H)
    rw [k, sum_TS]
    have c := congrArg (fun w : E => fderiv ℝ φ.1 z (0, w)) (H.cov z.1 z.2)
    have l : ∀ f : β → E, fderiv ℝ φ.1 z (0, ∑ b, ν.real {b} • f b) = ∑ b, ν.real {b} * fderiv ℝ φ.1 z (0, f b) :=
      fun f => by
        have : ((0 : E), ∑ b, ν.real {b} • f b) = ∑ b, ν.real {b} • ((0 : E), f b) := by
          have := _root_.map_sum (ContinuousLinearMap.inr ℝ E E) (fun b => ν.real {b} • f b) univ
          simp only [map_smul] at this
          exact this
        rw [this, _root_.map_sum]; simp only [map_smul, smul_eq_mul]
    beta_reduce at c
    rw [l, l] at c
    have t : ∀ b, (((1 / 2 : ℝ) • (N b * N b) + Dop (fld_kb Q H b) : Module.End ℝ (TS Q.nonneg Γ)) φ).1 z =
        1 / 2 * dir (nf n b z) (dir (nf n b z) φ.1) z - 1 / 2 * fderiv ℝ φ.1 z (0, S b z.1 z.2) := fun b => by
      change (1 / 2 : ℝ) • along (nf n b) (along (nf n b) φ.1) z + fderiv ℝ φ.1 z (kb S b z) = _
      have : kb S b z = (-(1 / 2 : ℝ)) • ((0 : E), S b z.1 z.2) := by simp [kb]
      rw [froz, this, map_smul]; simp only [smul_eq_mul]; ring
    simp only [t, smul_eq_mul, mul_sub, sum_sub_distrib]
    have q : ∀ b, ⟪z.2, n b z.1⟫ * dir (nf n b z) φ.1 z = fderiv ℝ φ.1 z (0, ⟪n b z.1, z.2⟫ • n b z.1) := fun b => by
      have : ((0 : E), ⟪n b z.1, z.2⟫ • n b z.1) = ⟪n b z.1, z.2⟫ • nf n b z := by simp [nf]
      rw [this, map_smul, smul_eq_mul, real_inner_comm]; rfl
    simp only [q]
    rw [← c, mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun b _ => by ring
  rw [integral_prod _ (P.int _ (NN Q H φ).2.1)]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero E ℝ)
  have a := fun b => vel_ibp Q (SC_dir Q.nonneg (0, n b x) φ.2.1) x (n b x)
  beta_reduce
  simp only [e]
  change ∫ v, (1 / 2 : ℝ) * ∑ b, ν.real {b} * (dir (0, n b x) (dir (0, n b x) φ.1) (x, v) -
    ⟪v, n b x⟫ * dir (0, n b x) φ.1 (x, v)) ∂stdGaussian E = 0
  have i : ∀ b, Integrable (fun v => ν.real {b} * (dir (0, n b x) (dir (0, n b x) φ.1) (x, v) -
      ⟪v, n b x⟫ * dir (0, n b x) φ.1 (x, v))) (stdGaussian E) := fun b => ((a b).2.1.sub (a b).1).const_mul _
  rw [integral_const_mul, integral_finsetSum _ fun b _ => i b]
  have : ∀ b, ∫ v, ν.real {b} * (dir (0, n b x) (dir (0, n b x) φ.1) (x, v) -
      ⟪v, n b x⟫ * dir (0, n b x) φ.1 (x, v)) ∂stdGaussian E = 0 := fun b => by
    rw [integral_const_mul, integral_sub (a b).2.1 (a b).1, (a b).2.2, sub_self, mul_zero]
  simp only [this, sum_const_zero, mul_zero]

/-- The mean under the reference law. -/
noncomputable def J (Q : Quad V Cv) (P : Prd V Γ s pr) : TS Q.nonneg Γ →ₗ[ℝ] ℝ where
  toFun φ := ∫ z, φ.1 z ∂pr.prod (stdGaussian E)
  map_add' φ ψ := integral_add (P.int _ φ.2.1) (P.int _ ψ.2.1)
  map_smul' c φ := integral_const_mul c φ.1

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem int_LL (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R) (γ : ℝ) (φ : TS Q.nonneg Γ) :
    J Q P (LL Q H γ φ) = 0 := by
  change ∫ z, (LL Q H γ φ).1 z ∂pr.prod (stdGaussian E) = 0
  rw [← rep_gen Q H γ φ]; exact int_gen Q P H φ.2 γ

/-- The second-order coefficient integrates to zero. -/
theorem second_mean (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R) (γ : ℝ)
    {φ : E × E → ℝ} (h : Test V Γ φ) :
    ∫ z, (palF (tO γ) tA (tK s n S ν)).2.1 φ z ∂pr.prod (stdGaussian E) = 0 := by
  let φ' : TS Q.nonneg Γ := ⟨φ, h⟩
  have e := (step_coeffs (γ := γ) Q H φ').2.1
  change (palF (tO γ) tA (tK s n S ν)).2.1 φ = _ at e
  rw [e]
  change J Q P ((1 / 2 : ℝ) • LL Q H γ (LL Q H γ φ') + NN Q H φ') = 0
  rw [map_add, map_smul, int_LL Q P H, show J Q P (NN Q H φ') = 0 from int_NN Q P H φ']; simp

/-- The third-order term of the noise. All derivatives act on `φ`, since the noise and its estimated
covariance depend on the position alone. -/
noncomputable def noiseTerm (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (ν : Measure β)
    (φ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ b, ν.real {b} * (1 / 4 * fderiv ℝ φ z (0, S b z.1 (s z.1)) +
    1 / 6 * along (nf n b) (along (nf n b) (along (nf n b) φ)) z -
    1 / 2 * fderiv ℝ (along (nf n b) φ) z (0, S b z.1 z.2))

/-- **The third-order coefficient** is that of the full-gradient step plus the noise term, in the mean. -/
theorem third_mean (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R) (γ : ℝ)
    {φ : E × E → ℝ} (h : Test V Γ φ) :
    ∫ z, (palF (tO γ) tA (tK s n S ν)).2.2 φ z ∂pr.prod (stdGaussian E) =
      ∫ z, (palF (tO γ) tA (tF s)).2.2 φ z ∂pr.prod (stdGaussian E) +
        ∫ z, noiseTerm s n S ν φ z ∂pr.prod (stdGaussian E) := by
  let φ' : TS Q.nonneg Γ := ⟨φ, h⟩
  have e := (step_coeffs (γ := γ) Q H φ').2.2
  have f := (rep_full (γ := γ) Q H).2.2 φ'
  change (palF (tO γ) tA (tK s n S ν)).2.2 φ = (palF (tO γ) tA (tF s)).2.2 φ + _ at e
  change (palF (tO γ) tA (tF s)).2.2 φ = _ at f
  have g : (fun z => (TT Q H φ').1 z) = noiseTerm s n S ν φ := funext fun z => by
    rw [show (TT Q H φ').1 z = _ from sum_TS _ _ _ φ' z]
    refine sum_congr rfl fun b _ => ?_
    have k : ∀ w : E, ((0 : E), (-(1 / 2 : ℝ)) • w) = (-(1 / 2 : ℝ)) • ((0 : E), w) := fun w => by simp
    change ν.real {b} • ((1 / 6 : ℝ) • along (nf n b) (along (nf n b) (along (nf n b) φ)) z +
      fderiv ℝ (along (nf n b) φ) z (0, (-(1 / 2 : ℝ)) • S b z.1 z.2) -
      (1 / 2 : ℝ) • fderiv ℝ φ z (0, (-(1 / 2 : ℝ)) • S b z.1 (s z.1))) = _
    rw [k, k, map_smul, map_smul]; simp only [smul_eq_mul]; ring
  rw [e, ← g, f]
  let F := (pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q))) (ex (Dop (fld_kf Q.nonneg H)))).2.2 φ'
  change J Q P (F + ((1 / 2 : ℝ) • (LL Q H γ (NN Q H φ') + NN Q H (LL Q H γ φ')) + TT Q H φ')) =
    J Q P F + J Q P (TT Q H φ')
  rw [map_add, map_add, map_smul, map_add, int_LL Q P H, show J Q P (NN Q H _) = 0 from int_NN Q P H _]; simp

end integrals

end noise

end RTS.BiasFormula
