import RTS.Directional.MiniBatchBias.MiniBatchSecondOrder

/-!
# The bias formula for score noise of any slow growth (paper: `thm:minibatch`)

The identities of `BiasTerm` and `BiasFormula` need smooth slow fields, a mean of zero and the covariance identity, and no
bound on the noise. `Alg` lists exactly these conditions.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowTerm

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm BiasFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {hV : ∀ z, 0 ≤ V z} {Cv : ℝ}
  {β : Type*} [Fintype β] [MeasurableSpace β] {s : E → E} {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} {γ : ℝ}

/-- Score `s`, batch noise `n` and estimated covariance `S`: smooth slow fields, mean zero, and `E S = E n nᵀ`. -/
structure Alg [Fintype β] [MeasurableSpace β] (V : E × E → ℝ) (Γ : Set E) (s : E → E) (n : β → E → E)
    (S : β → E → E →L[ℝ] E) (ν : Measure β) : Prop where
  scs : SC V fun z : E × E => s z.1
  scn : ∀ b, SC V fun z : E × E => n b z.1
  scS : ∀ b, SC V fun z : E × E => S b z.1
  ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x
  pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x
  pS : ∀ b, ∀ g ∈ Γ, ∀ x, S b (x + g) = S b x
  mean : ∀ x, ∑ b, ν.real {b} • n b x = 0
  cov : ∀ x w, ∑ b, ν.real {b} • S b x w = ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x

theorem fld_kf (hV : ∀ z, 0 ≤ V z) (H : Alg V Γ s n S ν) : Fld V Γ (kf s) :=
  ⟨SC.up hV H.scs, fun g hg z => by simp [kf, H.ps g hg]⟩

theorem fld_ka (hV : ∀ z, 0 ≤ V z) (H : Alg V Γ s n S ν) (b : β) : Fld V Γ (ka s n b) :=
  ⟨SC.up hV (H.scs.add (H.scn b)), fun g hg z => by simp [ka, H.ps g hg, H.pn b g hg]⟩

theorem fld_kb (Q : Quad V Cv) (H : Alg V Γ s n S ν) (b : β) : Fld V Γ (kb S b) :=
  ⟨SC.up Q.nonneg ((SC.app (H.scS b) (SC_snd Q)).smul _), fun g hg z => by simp [kb, H.pS b g hg]⟩

variable [MeasurableSingletonClass β] [IsProbabilityMeasure ν]

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem fld_nf (hV : ∀ z, 0 ≤ V z) (H : Alg V Γ s n S ν) (b : β) : Fld V Γ (nf n b) :=
  ⟨SC.up hV (H.scn b), fun g hg z => by simp [nf, H.pn b g hg]⟩

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem fld_sf (hV : ∀ z, 0 ≤ V z) (H : Alg V Γ s n S ν) (b : β) : Fld V Γ (sf s S b) :=
  ⟨SC.up hV ((SC.app (H.scS b) H.scs).smul _), fun g hg z => by simp [sf, H.pS b g hg, H.ps g hg]⟩

/-- The first and second orders of the kick on test functions. -/
noncomputable def K2 (Q : Quad V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 2 : ℝ) • (Dop (fld_ka Q.nonneg H b) * Dop (fld_ka Q.nonneg H b)) + Dop (fld_kb Q H b))

noncomputable def K3 (Q : Quad V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 6 : ℝ) • (Dop (fld_ka Q.nonneg H b) * Dop (fld_ka Q.nonneg H b) *
    Dop (fld_ka Q.nonneg H b)) + Dop (fld_kb Q H b) * Dop (fld_ka Q.nonneg H b))

/-- The noise part of the second order. -/
noncomputable def NN (Q : Quad V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  K2 Q H - (1 / 2 : ℝ) • (Dop (fld_kf Q.nonneg H) * Dop (fld_kf Q.nonneg H))

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem mean_field (H : Alg V Γ s n S ν) (L : E × E →L[ℝ] ℝ) (z : E × E) :
    ∑ b, ν.real {b} • L (nf n b z) = 0 := by
  have : ∀ b, ν.real {b} • L (nf n b z) = (L.comp (ContinuousLinearMap.inr ℝ E E)) (ν.real {b} • n b z.1) :=
    fun b => by rw [map_smul]; rfl
  simp only [this]; rw [← _root_.map_sum, H.mean, map_zero]

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem mean_nf (Q : Quad V Cv) (H : Alg V Γ s n S ν) :
    ∑ b, ν.real {b} • (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ)) = 0 := ext_TS fun φ z => by
  rw [sum_TS]; exact mean_field H (fderiv ℝ φ.1 z) z

theorem rep_kick (Q : Quad V Cv) (H : Alg V Γ s n S ν) :
    Rep3 Q.nonneg Γ (tK s n S ν) (Dop (fld_kf Q.nonneg H), K2 Q H, K3 Q H) := by
  refine ⟨fun φ => funext fun z => ?_, fun φ => funext fun z => ?_, fun φ => funext fun z => ?_⟩
  · change ∑ b, ν.real {b} • fderiv ℝ φ.1 z (ka s n b z) = fderiv ℝ φ.1 z (kf s z)
    have e : ∀ b, ka s n b z = kf s z + nf n b z := fun b => by simp [ka, kf, nf]
    simp only [e, map_add, smul_add]
    rw [sum_add_distrib, mean_field H, add_zero, ← sum_smul, w_sum, one_smul]
  · rw [show (K2 Q H φ).1 z = _ from sum_TS _ _ _ φ z]; rfl
  · rw [show (K3 Q H φ).1 z = _ from sum_TS _ _ _ φ z]; rfl

/-- The third-order term of the noise, as an operator. -/
noncomputable def TT (Q : Quad V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 6 : ℝ) • (Dop (fld_nf Q.nonneg H b) * Dop (fld_nf Q.nonneg H b) *
    Dop (fld_nf Q.nonneg H b)) + Dop (fld_kb Q H b) * Dop (fld_nf Q.nonneg H b) -
      (1 / 2 : ℝ) • Dop (fld_sf Q.nonneg H b))

theorem T1_eq (Q : Quad V Cv) (H : Alg V Γ s n S ν) :
    K3 Q H - (1 / 6 : ℝ) • (Dop (fld_kf Q.nonneg H) * Dop (fld_kf Q.nonneg H) * Dop (fld_kf Q.nonneg H)) -
      (1 / 2 : ℝ) • (Dop (fld_kf Q.nonneg H) * NN Q H + NN Q H * Dop (fld_kf Q.nonneg H)) = TT Q H := by
  have ad : ∀ b, (Dop (fld_ka Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ)) =
      Dop (fld_kf Q.nonneg H) + Dop (fld_nf Q.nonneg H b) := fun b =>
    Dop_add _ _ _ fun z => by simp [ka, kf, nf]
  have up : ∀ (Y : E × E → E × E), (∀ x v w, Y (x, v) = Y (x, w)) → SC V Y → ∀ z (c : E),
      fderiv ℝ Y z (0, c) = 0 := fun Y hY hs z c => fderiv_froz hs.1 fun t => by
    obtain ⟨x, v⟩ := z
    have : ((x, v) : E × E) + t • ((0 : E), c) = (x, v + t • c) := by simp
    rw [this]; exact hY _ _ _
  have fk : ∀ z (c : E), fderiv ℝ (kf s) z (0, c) = 0 := up _ (fun _ _ _ => rfl) (fld_kf Q.nonneg H).sc
  have fn : ∀ b z (c : E), fderiv ℝ (nf n b) z (0, c) = 0 := fun b =>
    up _ (fun _ _ _ => rfl) (fld_nf Q.nonneg H b).sc
  have fb : ∀ b z (c : E), fderiv ℝ (kb S b) z (0, c) = (0, (-(1 / 2 : ℝ)) • S b z.1 c) := fun b z c => by
    have hd : DifferentiableAt ℝ (kb S b) z := ((fld_kb Q H b).sc.1.differentiable (by simp)).differentiableAt
    rw [← hd.lineDeriv_eq_fderiv]
    have e : ∀ t : ℝ, kb S b (z + t • ((0 : E), c)) = kb S b z + t • ((0 : E), (-(1 / 2 : ℝ)) • S b z.1 c) := by
      intro t
      obtain ⟨x, v⟩ := z
      simp only [kb, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, map_add, map_smul]
      congr 1; module
    have : HasDerivAt (fun t : ℝ => kb S b (z + t • ((0 : E), c)))
        ((0 : E), (-(1 / 2 : ℝ)) • S b z.1 c) 0 := by
      simp only [e]
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : E), (-(1 / 2 : ℝ)) • S b z.1 c)).const_add (kb S b z)
    exact this.deriv
  have z0 : Fld V Γ fun _ => (0 : E × E) := fld_const Q.nonneg 0
  have d0 : (Dop z0 : Module.End ℝ (TS Q.nonneg Γ)) = 0 := ext_TS fun φ z => by
    change fderiv ℝ φ.1 z 0 = 0; exact map_zero _
  have key := batches (R := Module.End ℝ (TS Q.nonneg Γ)) (fun b => ν.real {b}) w_sum (B := Dop (fld_kf Q.nonneg H))
    (P := fun b => Dop (fld_nf Q.nonneg H b)) (E := fun b => Dop (fld_kb Q H b))
    (F := fun b => Dop (fld_sf Q.nonneg H b)) (mean_nf Q H)
    (fun b => by
      have := Dop_comm (hV := Q.nonneg) (fld_nf Q.nonneg H b) (fld_kf Q.nonneg H) z0 fun z => by
        change fderiv ℝ (kf s) z (0, _) = fderiv ℝ (nf n b) z (0, _) + 0
        rw [fk, fn, add_zero]
      rw [this, d0, add_zero])
    (fun b => Dop_comm (hV := Q.nonneg) (fld_kf Q.nonneg H) (fld_kb Q H b) (fld_sf Q.nonneg H b) fun z => by
      change fderiv ℝ (kb S b) z (0, _) = fderiv ℝ (kf s) z (0, _) + _
      rw [fk, fb, zero_add]; rfl)
  simp only [K3, NN, K2, ad, TT]
  exact key

variable [FiniteDimensional ℝ E]

/-- The generator on test functions. -/
noncomputable def LL (Q : Quad V Cv) (H : Alg V Γ s n S ν) (γ : ℝ) : Module.End ℝ (TS Q.nonneg Γ) :=
  (2 : ℝ) • OO Q Γ (γ / 2) + (2 : ℝ) • Dop (fld_dr Q) + Dop (fld_kf Q.nonneg H)

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem rep_gen (Q : Quad V Cv) (H : Alg V Γ s n S ν) (γ : ℝ) :
    Rep Q.nonneg Γ (gen s γ) (LL Q H γ) := fun φ => funext fun z => by
  change _ = (2 : ℝ) • (OO Q Γ (γ / 2) φ).1 z + (2 : ℝ) • along dr φ.1 z + along (kf s) φ.1 z
  rw [← rep_gO Q (γ / 2) φ, gen_split Q.nonneg φ.2.1]

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem rep_full (Q : Quad V Cv) (H : Alg V Γ s n S ν) :
    Rep3 Q.nonneg Γ (palF (tO γ) tA (tF s)) (pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q)))
      (ex (Dop (fld_kf Q.nonneg H)))) := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  have f := rep_det (dirac ()) Q.nonneg (fld_kf Q.nonneg H)
  exact (((o.tr a).tr f).tr a).tr o

theorem rep_step (Q : Quad V Cv) (H : Alg V Γ s n S ν) :
    Rep3 Q.nonneg Γ (palF (tO γ) tA (tK s n S ν)) (pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q)))
      (Dop (fld_kf Q.nonneg H), K2 Q H, K3 Q H)) := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  exact (((o.tr a).tr (rep_kick Q H)).tr a).tr o

/-- The three coefficients of the step with noise. -/
theorem step_coeffs (Q : Quad V Cv) (H : Alg V Γ s n S ν) (φ : TS Q.nonneg Γ) :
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
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
/-- The generator integrates to zero. -/
theorem int_gen (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) {φ : E × E → ℝ}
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
theorem int_NN (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (φ : TS Q.nonneg Γ) :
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

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem int_LL (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (γ : ℝ) (φ : TS Q.nonneg Γ) :
    J Q P (LL Q H γ φ) = 0 := by
  change ∫ z, (LL Q H γ φ).1 z ∂pr.prod (stdGaussian E) = 0
  rw [← rep_gen Q H γ φ]; exact int_gen Q P H φ.2 γ

/-- The second-order coefficient integrates to zero. -/
theorem second_mean (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (γ : ℝ)
    {φ : E × E → ℝ} (h : Test V Γ φ) :
    ∫ z, (palF (tO γ) tA (tK s n S ν)).2.1 φ z ∂pr.prod (stdGaussian E) = 0 := by
  let φ' : TS Q.nonneg Γ := ⟨φ, h⟩
  have e := (step_coeffs (γ := γ) Q H φ').2.1
  change (palF (tO γ) tA (tK s n S ν)).2.1 φ = _ at e
  rw [e]
  change J Q P ((1 / 2 : ℝ) • LL Q H γ (LL Q H γ φ') + NN Q H φ') = 0
  rw [map_add, map_smul, int_LL Q P H, show J Q P (NN Q H φ') = 0 from int_NN Q P H φ']; simp

/-- **The third-order coefficient** is that of the full-gradient step plus the noise term, in the mean. -/
theorem third_mean (Q : Quad V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (γ : ℝ)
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

end RTS.GrowTerm
