import RTS.Models.ModelAlgorithm.ModelVelocityRefresh
import RTS.Accuracy.GrowingNoise.GrowthBiasFormula

/-!
# The algebra of one step for potentials of any growth (paper: `thm:models`)

The coefficients of the palindromic step, and their means under the target. `second_mean` says that the second-order coefficient has
mean zero, and `third_mean` that the third-order coefficient has the mean of the full-gradient step plus that of the noise term of
`thm:minibatch`. The statements and proofs are those of `GrowTerm`, with the weaker condition `Vel` on the weight in place of
`KineticRefresh.Quad`. `prd` says that slow functions are integrable under the target of a model, and that the score identity holds.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunAlg

open ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias StepSplitting SplitStep MdlRunVel
open KineticRefresh (mv velF lap gO SC_dir gauss_dom)
open BiasTerm (nf sf batches Dop_add Dop_comm fderiv_froz along_two ext_TS sum_TS w_sum)
open BiasFormula (noise_two rep_det tF gen_split Prd noiseTerm)
open GrowTerm (Alg fld_kf fld_ka fld_nf fld_sf mean_field)

section fields
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {Cv : ℝ}

theorem fld_dr (Q : Vel V Cv) : Fld V Γ (dr : E × E → E × E) := by
  refine ⟨?_, fun g _ z => by simp [dr]⟩
  have : SC V fun z => (((1 / 2 : ℝ) • (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E))) z := by
    refine SC_linear Q.nonneg _ (slow_sq Q.nonneg Q.C0 fun z => ?_)
    have e : (((1 / 2 : ℝ) • (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E))) z = dr z := by
      simp [dr]
    rw [e]
    have : ‖dr z‖ ≤ ‖z.2‖ := by
      simp only [dr, Prod.norm_def, norm_zero, norm_smul]
      rw [max_eq_left (by positivity)]; norm_num; linarith [norm_nonneg z.2]
    exact (by gcongr : ‖dr z‖ ^ 2 ≤ ‖z.2‖ ^ 2).trans (Q.vel z)
  convert this using 2 with z
  simp [dr]

theorem fld_vel [FiniteDimensional ℝ E] (Q : Vel V Cv) : Fld V Γ (velF : E × E → E × E) :=
  ⟨SC_vel Q, fun g _ z => by simp [velF]⟩

theorem SC_snd (Q : Vel V Cv) : SC V fun z : E × E => z.2 :=
  SC_linear Q.nonneg (ContinuousLinearMap.snd ℝ E E) (slow_sq Q.nonneg Q.C0 fun z => Q.vel z)

end fields

section refresh
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E} {Cv : ℝ}

/-- The refresh operator on test functions. -/
noncomputable def OO (Q : Vel V Cv) (Γ : Set E) (γ : ℝ) : Module.End ℝ (TS Q.nonneg Γ) :=
  γ • (∑ i, Dop (fld_const Q.nonneg (0, stdOrthonormalBasis ℝ E i)) *
    Dop (fld_const Q.nonneg (0, stdOrthonormalBasis ℝ E i))) + (-γ) • Dop (fld_vel Q)

theorem rep_gO (Q : Vel V Cv) (γ : ℝ) : Rep Q.nonneg Γ (gO γ) (OO Q Γ γ) := fun φ => funext fun z => by
  have := sum_TS (univ : Finset (Fin (Module.finrank ℝ E))) (fun _ => (1 : ℝ))
    (fun i => Dop (fld_const (Γ := Γ) Q.nonneg (0, stdOrthonormalBasis ℝ E i)) *
      Dop (fld_const Q.nonneg (0, stdOrthonormalBasis ℝ E i))) φ z
  simp only [one_smul] at this
  change γ • lap φ.1 z + (-γ) • along velF φ.1 z = γ • _ + (-γ) • along velF φ.1 z
  congr 2
  exact this.symm

theorem rep_O (Q : Vel V Cv) (γ : ℝ) : Rep3 Q.nonneg Γ (tO γ) (ex (OO Q Γ (γ / 2))) := by
  have r := rep_gO (Γ := Γ) Q (γ / 2)
  refine ⟨r, fun φ => funext fun z => ?_, fun φ => funext fun z => ?_⟩
  · change (1 / 2 : ℝ) • gO (γ / 2) (gO (γ / 2) φ.1) z = _
    rw [r, r]; rfl
  · change (1 / 6 : ℝ) • gO (γ / 2) (gO (γ / 2) (gO (γ / 2) φ.1)) z = _
    rw [r, r, r]; rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts in the velocity at a fixed position. -/
theorem vel_ibp (Q : Vel V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (x e : E) :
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

variable {pr : Measure E} {s : E → E}

/-- The refresh leaves the reference law invariant. -/
theorem int_gO (Q : Vel V Cv) (P : Prd V Γ s pr) {φ : E × E → ℝ} (h : SC V φ) (γ : ℝ) :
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

/-- The mean under the reference law. -/
noncomputable def J (Q : Vel V Cv) (P : Prd V Γ s pr) : TS Q.nonneg Γ →ₗ[ℝ] ℝ where
  toFun φ := ∫ z, φ.1 z ∂pr.prod (stdGaussian E)
  map_add' φ ψ := integral_add (P.int _ φ.2.1) (P.int _ ψ.2.1)
  map_smul' c φ := integral_const_mul c φ.1

end refresh

section noise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {hV : ∀ z, 0 ≤ V z} {Cv : ℝ}
  {β : Type*} [Fintype β] [MeasurableSpace β] {s : E → E} {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} {γ : ℝ}

theorem fld_kb (Q : Vel V Cv) (H : Alg V Γ s n S ν) (b : β) : Fld V Γ (kb S b) :=
  ⟨SC.up Q.nonneg ((SC.app (H.scS b) (SC_snd Q)).smul _), fun g hg z => by simp [kb, H.pS b g hg]⟩

variable [MeasurableSingletonClass β] [IsProbabilityMeasure ν]

/-- The first and second orders of the kick on test functions. -/
noncomputable def K2 (Q : Vel V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 2 : ℝ) • (Dop (fld_ka Q.nonneg H b) * Dop (fld_ka Q.nonneg H b)) + Dop (fld_kb Q H b))

noncomputable def K3 (Q : Vel V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 6 : ℝ) • (Dop (fld_ka Q.nonneg H b) * Dop (fld_ka Q.nonneg H b) *
    Dop (fld_ka Q.nonneg H b)) + Dop (fld_kb Q H b) * Dop (fld_ka Q.nonneg H b))

/-- The noise part of the second order. -/
noncomputable def NN (Q : Vel V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  K2 Q H - (1 / 2 : ℝ) • (Dop (fld_kf Q.nonneg H) * Dop (fld_kf Q.nonneg H))

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem mean_nf (Q : Vel V Cv) (H : Alg V Γ s n S ν) :
    ∑ b, ν.real {b} • (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ)) = 0 := ext_TS fun φ z => by
  rw [sum_TS]; exact mean_field H (fderiv ℝ φ.1 z) z

theorem rep_kick (Q : Vel V Cv) (H : Alg V Γ s n S ν) :
    Rep3 Q.nonneg Γ (tK s n S ν) (Dop (fld_kf Q.nonneg H), K2 Q H, K3 Q H) := by
  refine ⟨fun φ => funext fun z => ?_, fun φ => funext fun z => ?_, fun φ => funext fun z => ?_⟩
  · change ∑ b, ν.real {b} • fderiv ℝ φ.1 z (ka s n b z) = fderiv ℝ φ.1 z (kf s z)
    have e : ∀ b, ka s n b z = kf s z + nf n b z := fun b => by simp [ka, kf, nf]
    simp only [e, map_add, smul_add]
    rw [sum_add_distrib, mean_field H, add_zero, ← sum_smul, w_sum, one_smul]
  · rw [show (K2 Q H φ).1 z = _ from sum_TS _ _ _ φ z]; rfl
  · rw [show (K3 Q H φ).1 z = _ from sum_TS _ _ _ φ z]; rfl

/-- The third-order term of the noise, as an operator. -/
noncomputable def TT (Q : Vel V Cv) (H : Alg V Γ s n S ν) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 6 : ℝ) • (Dop (fld_nf Q.nonneg H b) * Dop (fld_nf Q.nonneg H b) *
    Dop (fld_nf Q.nonneg H b)) + Dop (fld_kb Q H b) * Dop (fld_nf Q.nonneg H b) -
      (1 / 2 : ℝ) • Dop (fld_sf Q.nonneg H b))

theorem T1_eq (Q : Vel V Cv) (H : Alg V Γ s n S ν) :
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
noncomputable def LL (Q : Vel V Cv) (H : Alg V Γ s n S ν) (γ : ℝ) : Module.End ℝ (TS Q.nonneg Γ) :=
  (2 : ℝ) • OO Q Γ (γ / 2) + (2 : ℝ) • Dop (fld_dr Q) + Dop (fld_kf Q.nonneg H)

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem rep_gen (Q : Vel V Cv) (H : Alg V Γ s n S ν) (γ : ℝ) :
    Rep Q.nonneg Γ (gen s γ) (LL Q H γ) := fun φ => funext fun z => by
  change _ = (2 : ℝ) • (OO Q Γ (γ / 2) φ).1 z + (2 : ℝ) • along dr φ.1 z + along (kf s) φ.1 z
  rw [← rep_gO Q (γ / 2) φ, gen_split Q.nonneg φ.2.1]

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem rep_full (Q : Vel V Cv) (H : Alg V Γ s n S ν) :
    Rep3 Q.nonneg Γ (palF (tO γ) tA (tF s)) (pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q)))
      (ex (Dop (fld_kf Q.nonneg H)))) := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  have f := rep_det (dirac ()) Q.nonneg (fld_kf Q.nonneg H)
  exact (((o.tr a).tr f).tr a).tr o

theorem rep_step (Q : Vel V Cv) (H : Alg V Γ s n S ν) :
    Rep3 Q.nonneg Γ (palF (tO γ) tA (tK s n S ν)) (pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q)))
      (Dop (fld_kf Q.nonneg H), K2 Q H, K3 Q H)) := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  exact (((o.tr a).tr (rep_kick Q H)).tr a).tr o

/-- The three coefficients of the step with noise. -/
theorem step_coeffs (Q : Vel V Cv) (H : Alg V Γ s n S ν) (φ : TS Q.nonneg Γ) :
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
theorem int_gen (Q : Vel V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) {φ : E × E → ℝ}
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
theorem int_NN (Q : Vel V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (φ : TS Q.nonneg Γ) :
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
theorem int_LL (Q : Vel V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (γ : ℝ) (φ : TS Q.nonneg Γ) :
    J Q P (LL Q H γ φ) = 0 := by
  change ∫ z, (LL Q H γ φ).1 z ∂pr.prod (stdGaussian E) = 0
  rw [← rep_gen Q H γ φ]; exact int_gen Q P H φ.2 γ

/-- The second-order coefficient integrates to zero. -/
theorem second_mean (Q : Vel V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (γ : ℝ)
    {φ : E × E → ℝ} (h : Test V Γ φ) :
    ∫ z, (palF (tO γ) tA (tK s n S ν)).2.1 φ z ∂pr.prod (stdGaussian E) = 0 := by
  let φ' : TS Q.nonneg Γ := ⟨φ, h⟩
  have e := (step_coeffs (γ := γ) Q H φ').2.1
  change (palF (tO γ) tA (tK s n S ν)).2.1 φ = _ at e
  rw [e]
  change J Q P ((1 / 2 : ℝ) • LL Q H γ (LL Q H γ φ') + NN Q H φ') = 0
  rw [map_add, map_smul, int_LL Q P H, show J Q P (NN Q H φ') = 0 from int_NN Q P H φ']; simp

/-- **The third-order coefficient** is that of the full-gradient step plus the noise term, in the mean. -/
theorem third_mean (Q : Vel V Cv) (P : Prd V Γ s pr) (H : Alg V Γ s n S ν) (γ : ℝ)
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

/-- **The target of a model.** Slow functions are integrable, and the score identity holds. -/
theorem prd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ} {F s : E → E} (h : MdlDefs.Model L F) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (cs : Continuous s) :
    Prd (MdlDefs.Nm L) {0} s (volume.tilted fun x => -L x) :=
  ⟨MdlCutLaw.prob_pos h, fun f hf => MdlCutLaw.sc_int h hf, fun φ hφ => by
    have := MdlCutLaw.mean_zero h gr cs 0 hφ.1
    simpa [gen, MdlCutLaw.law] using this⟩

end RTS.MdlRunAlg
