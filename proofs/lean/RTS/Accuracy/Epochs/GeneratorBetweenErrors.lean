import RTS.Accuracy.Epochs.DataPasses
import RTS.Accuracy.Epochs.WordThirdOrder
import RTS.Directional.MiniBatchBias.MiniBatchSecondOrder

/-!
# The generator between two errors (paper: `thm:epochs`)

`sandwich` is the operator identity behind the coefficient of `h²` for steps without damping. With `N = n·∇ᵥ` for an error `n(x)`
the product `N L N` is the mean of `N N L` and `L N N` up to the first-order operator `((n·∇ₓ) n)·∇ᵥ`. `sandwich_word` is the
same identity for the sum of the errors of a word of batches. `EpoRand` uses it.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoCoef

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep ChainStep BiasTerm BiasFormula MinibatchBias EpoStep EpoWord EpoExp EpoAlg EpoCoeff
  EpoLaw EpoMean EpoBias EpoThird

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {β Ω : Type*} {Cv : ℝ}
  {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ}

/-- The derivative of the error along the error, `(n_b·∇) n_b`. -/
noncomputable def slf (n : β → E → E) (b : β) (x : E) : E := fderiv ℝ (n b) x (n b x)

theorem fld_fd {X Y : E × E → E × E} (hX : Fld V Γ X) (hY : Fld V Γ Y) : Fld V Γ fun z => fderiv ℝ X z (Y z) :=
  ⟨SC.app hX.sc.fderiv hY.sc, fun g hg z => by
    have e : fderiv ℝ X (z + (g, 0)) = fderiv ℝ X z := by
      rw [← fderiv_comp_add_right, show (fun y => X (y + (g, 0))) = X from funext (hX.inv g hg)]
    simp only [e, hY.inv g hg z]⟩

theorem fld_sub {X Y : E × E → E × E} (hX : Fld V Γ X) (hY : Fld V Γ Y) : Fld V Γ fun z => X z - Y z :=
  ⟨by
    have := hX.sc.add (hY.sc.smul (-1))
    convert this using 2 with z
    rw [neg_one_smul, sub_eq_add_neg], fun g hg z => by simp only [hX.inv g hg z, hY.inv g hg z]⟩

section ring
variable {A : Type*} [Ring A] [Algebra ℝ A] {N O D W Z : A}

theorem sand_refresh {c : ℝ} (h : N * O = O * N - c • N) : N * O * N = (1 / 2 : ℝ) • (N * N * O + O * N * N) := by
  have a : N * N * O = N * O * N - c • (N * N) :=
    (mul_assoc _ _ _).trans ((congrArg (N * ·) h).trans (by simp only [mul_sub, mul_smul_comm, ← mul_assoc]))
  have b : O * N * N = N * O * N + c • (N * N) := by
    have : O * N = N * O + c • N := by rw [h]; abel
    exact (congrArg (· * N) this).trans (by simp only [add_mul, smul_mul_assoc])
  rw [a, b]; module

theorem sand_drift (h1 : N * D = D * N + W) (h2 : N * W = W * N + Z) :
    N * D * N = (1 / 2 : ℝ) • (N * N * D + D * N * N) - (1 / 2 : ℝ) • Z := by
  have a : N * N * D = N * D * N + (W * N + Z) :=
    (mul_assoc _ _ _).trans ((congrArg (N * ·) h1).trans (by simp only [mul_add, h2, ← mul_assoc]))
  have b : D * N * N = N * D * N - W * N := by
    have : D * N = N * D - W := by rw [h1]; abel
    exact (congrArg (· * N) this).trans (by simp only [sub_mul])
  rw [a, b]; module

theorem sand_comm (h : D * N = N * D) : N * D * N = (1 / 2 : ℝ) • (N * N * D + D * N * N) := by
  have a : N * N * D = N * D * N := (mul_assoc _ _ _).trans ((congrArg (N * ·) h.symm).trans (mul_assoc _ _ _).symm)
  have b : D * N * N = N * D * N := by rw [h]
  rw [a, b]; module

end ring

section fields

theorem nf_deriv (hV : ∀ z, 0 ≤ V z) (H : Reg V Γ s n S Kh h₀ R) (b : β) (z c : E × E) :
    fderiv ℝ (nf n b) z c = (0, fderiv ℝ (n b) z.1 c.1) := by
  have d : HasFDerivAt (n b) (fderiv ℝ (n b) z.1) z.1 := by
    have k := (contDiff_snd.comp (fld_nf hV H b).sc.1).comp (contDiff_id.prodMk (contDiff_const (c := (0 : E))))
    exact ((k.differentiable (by simp)).differentiableAt).hasFDerivAt
  have := (ContinuousLinearMap.inr ℝ E E).hasFDerivAt.comp z (d.comp z hasFDerivAt_fst)
  exact congrArg (fun L => L c) this.fderiv

theorem dr_deriv (z c : E × E) : fderiv ℝ (dr : E × E → E × E) z c = dr c := by
  have e : (dr : E × E → E × E) = ⇑((1 / 2 : ℝ) • (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E) :
      (E × E) →L[ℝ] E × E) := by
    funext z; simp [dr]
  rw [e, ContinuousLinearMap.fderiv]

/-- The first commutator of the error and the drift. -/
noncomputable def W1 (n : β → E → E) (b : β) (z : E × E) : E × E :=
  ((1 / 2 : ℝ) • n b z.1, (-(1 / 2 : ℝ)) • fderiv ℝ (n b) z.1 z.2)

variable [FiniteDimensional ℝ E]

theorem com_fst (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) (z : E × E) :
    fderiv ℝ dr z (nf n b z) = fderiv ℝ (nf n b) z (dr z) + W1 n b z := by
  rw [dr_deriv, nf_deriv Q.nonneg H]; simp [dr, nf, W1]

theorem fld_W1 (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) : Fld V Γ (W1 n b) := by
  have := fld_sub (fld_fd (fld_dr Q) (fld_nf Q.nonneg H b)) (fld_fd (fld_nf Q.nonneg H b) (fld_dr Q))
  rwa [show (fun z => fderiv ℝ dr z (nf n b z) - fderiv ℝ (nf n b) z (dr z)) = W1 n b from funext fun z => by
    rw [com_fst Q H]; abel] at this

theorem com_snd (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) (z : E × E) :
    fderiv ℝ (W1 n b) z (nf n b z) = fderiv ℝ (nf n b) z (W1 n b z) + (0, -slf n b z.1) := by
  have a : fderiv ℝ (W1 n b) z (nf n b z) = (0, (-(1 / 2 : ℝ)) • slf n b z.1) := by
    rw [← (((fld_W1 Q H b).sc.1.differentiable (by simp)).differentiableAt (x := z)).lineDeriv_eq_fderiv, lineDeriv]
    have e : (fun t : ℝ => W1 n b (z + t • nf n b z)) = fun t => W1 n b z + t • ((0 : E), (-(1 / 2 : ℝ)) • slf n b z.1) := by
      funext t
      refine Prod.ext (by simp [W1, nf]) ?_
      simp only [W1, nf, slf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, map_add, map_smul,
        smul_add, smul_comm t]
    rw [e]
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : E), (-(1 / 2 : ℝ)) • slf n b z.1)).const_add (W1 n b z)
    exact this.deriv.trans (one_smul _ _)
  rw [a, nf_deriv Q.nonneg H]
  refine Prod.ext (by simp) ?_
  change (-(1 / 2 : ℝ)) • slf n b z.1 = fderiv ℝ (n b) z.1 ((1 / 2 : ℝ) • n b z.1) + -slf n b z.1
  rw [map_smul, slf]; module

theorem fld_slf (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (b : β) : Fld V Γ fun z : E × E => ((0 : E), -slf n b z.1) := by
  have := fld_sub (fld_fd (fld_W1 Q H b) (fld_nf Q.nonneg H b)) (fld_fd (fld_nf Q.nonneg H b) (fld_W1 Q H b))
  rwa [show (fun z => fderiv ℝ (W1 n b) z (nf n b z) - fderiv ℝ (nf n b) z (W1 n b z)) = fun z : E × E => ((0 : E), -slf n b z.1)
    from funext fun z => by rw [com_snd Q H]; abel] at this

variable (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R)

theorem refresh_com (γ : ℝ) (b : β) : (Dop (fld_nf Q.nonneg H b) * OO Q Γ γ : Module.End ℝ (TS Q.nonneg Γ)) =
    OO Q Γ γ * Dop (fld_nf Q.nonneg H b) - γ • Dop (fld_nf Q.nonneg H b) := by
  have z0 : Fld V Γ fun _ => (0 : E × E) := fld_const Q.nonneg 0
  have c : ∀ e : E, (Dop (fld_nf Q.nonneg H b) * Dop (fld_const Q.nonneg (0, e)) : Module.End ℝ (TS Q.nonneg Γ)) =
      Dop (fld_const Q.nonneg (0, e)) * Dop (fld_nf Q.nonneg H b) := fun e => by
    rw [Dop_comm (fld_nf Q.nonneg H b) (fld_const Q.nonneg (0, e)) z0 fun z => ?_, Dop_zero z0 fun _ => rfl, add_zero]
    rw [nf_deriv Q.nonneg H]; simp; rfl
  have v : (Dop (fld_nf Q.nonneg H b) * Dop (fld_vel Q) : Module.End ℝ (TS Q.nonneg Γ)) =
      Dop (fld_vel Q) * Dop (fld_nf Q.nonneg H b) + Dop (fld_nf Q.nonneg H b) := Dop_comm _ _ _ fun z => by
    have e : (velF : E × E → E × E) = ⇑((ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)) := by
      funext z; simp [velF]
    rw [nf_deriv Q.nonneg H, e, ContinuousLinearMap.fderiv]; simp [nf]
  have cc : ∀ e : E, (Dop (fld_nf Q.nonneg H b) * (Dop (fld_const Q.nonneg (0, e)) * Dop (fld_const Q.nonneg (0, e))) :
      Module.End ℝ (TS Q.nonneg Γ)) = Dop (fld_const Q.nonneg (0, e)) * Dop (fld_const Q.nonneg (0, e)) *
        Dop (fld_nf Q.nonneg H b) := fun e => by rw [← mul_assoc, c, mul_assoc, c, mul_assoc]
  rw [OO, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_sum, sum_mul, v]
  simp only [cc]
  module

theorem kick_com (b : β) : (Dop (H.kf Q.nonneg) * Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ)) =
    Dop (fld_nf Q.nonneg H b) * Dop (H.kf Q.nonneg) := by
  have z0 : Fld V Γ fun _ => (0 : E × E) := fld_const Q.nonneg 0
  rw [Dop_comm (H.kf Q.nonneg) (fld_nf Q.nonneg H b) z0 fun z => ?_, Dop_zero z0 fun _ => rfl, add_zero]
  rw [nf_deriv Q.nonneg H, fderiv_froz (H.kf Q.nonneg).sc.1 fun t => by obtain ⟨x, v⟩ := z; simp [kf, nf]]
  simp [kf]

/-- **The generator between two errors.** -/
theorem sandwich (γ : ℝ) (b : β) : (Dop (fld_nf Q.nonneg H b) * L0 Q H γ * Dop (fld_nf Q.nonneg H b) :
    Module.End ℝ (TS Q.nonneg Γ)) = (1 / 2 : ℝ) • (Dop (fld_nf Q.nonneg H b) * Dop (fld_nf Q.nonneg H b) * L0 Q H γ +
      L0 Q H γ * (Dop (fld_nf Q.nonneg H b) * Dop (fld_nf Q.nonneg H b))) - Dop (fld_slf Q H b) := by
  have o := sand_refresh (A := Module.End ℝ (TS Q.nonneg Γ)) (refresh_com Q H (γ / 2) b)
  have a := sand_drift (A := Module.End ℝ (TS Q.nonneg Γ)) (Dop_comm (hV := Q.nonneg) (fld_nf Q.nonneg H b) (fld_dr Q) (fld_W1 Q H b) (com_fst Q H b))
    (Dop_comm (fld_nf Q.nonneg H b) (fld_W1 Q H b) (fld_slf Q H b) (com_snd Q H b))
  have k := sand_comm (A := Module.End ℝ (TS Q.nonneg Γ)) (kick_com Q H b)
  rw [L0]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
  rw [o, a, k]
  module

omit [FiniteDimensional ℝ E] in
/-- The sum of the errors of a word is an error of the same kind. -/
theorem word_reg (hV : ∀ z, 0 ≤ V z) (H : Reg V Γ s n S Kh h₀ R) (u : List β) : ∃ R', Reg V Γ s (fun _ : Unit => nS n u) (fun _ _ => 0)
    (fun _ _ _ => 1) h₀ R' := by
  have R0 := H.R0
  have sc : SC V fun z : E × E => nS n u z.1 := by
    induction u with
    | nil => exact SC.const hV 0
    | cons b u ih => simpa only [nS, List.map_cons, List.sum_cons] using (H.scn b).add ih
  have bd : ∀ x, ‖nS n u x‖ ≤ u.length * R := fun x => by
    induction u with
    | nil => simp [nS]
    | cons b u ih =>
      have ih := ih (by
        clear ih sc
        induction u with
        | nil => exact SC.const hV 0
        | cons b u ih => simpa only [nS, List.map_cons, List.sum_cons] using (H.scn b).add ih)
      rw [nS, List.map_cons, List.sum_cons, List.length_cons]; push_cast
      refine (norm_add_le _ _).trans ?_
      have := H.bn b x
      rw [nS] at ih; linarith
  refine ⟨(u.length + 1) * R, by positivity, H.scs, fun _ => sc, fun _ => SC.const hV 0, H.ps, fun _ g hg x => by
    simp only [nS, H.pn _ g hg], fun _ _ _ _ => rfl, fun z => (H.bs z).trans ?_, fun _ x => (bd x).trans (by linarith),
    fun _ x => by rw [norm_zero]; positivity, fun h h0 _ _ x => ?_, fun _ _ => continuous_const⟩
  · have := hV z
    gcongr
    nlinarith [(Nat.cast_nonneg u.length : (0 : ℝ) ≤ u.length)]
  · rw [smul_zero, sub_zero, sub_self, norm_zero]; positivity

/-- The sum of the errors of the word `u`, as a field on phase space. -/
theorem fld_slfw (Q : Quad V Cv) (H : Reg V Γ s n S Kh h₀ R) (u : List β) :
    Fld V Γ fun z : E × E => ((0 : E), -slf (nS n) u z.1) := by
  obtain ⟨R', H'⟩ := word_reg Q.nonneg H u
  exact fld_slf Q H' ()

/-- **The generator between two sums of errors.** -/
theorem sandwich_word (γ : ℝ) (u : List β) : ((u.map fun b => Dop (fld_nf Q.nonneg H b)).sum * L0 Q H γ *
    (u.map fun b => Dop (fld_nf Q.nonneg H b)).sum : Module.End ℝ (TS Q.nonneg Γ)) =
      (1 / 2 : ℝ) • ((u.map fun b => Dop (fld_nf Q.nonneg H b)).sum * (u.map fun b => Dop (fld_nf Q.nonneg H b)).sum * L0 Q H γ +
      L0 Q H γ * ((u.map fun b => Dop (fld_nf Q.nonneg H b)).sum * (u.map fun b => Dop (fld_nf Q.nonneg H b)).sum)) -
        Dop (fld_slfw Q H u) := by
  obtain ⟨R', H'⟩ := word_reg Q.nonneg H u
  have e : ((u.map fun b => Dop (fld_nf Q.nonneg H b)).sum : Module.End ℝ (TS Q.nonneg Γ)) = Dop (fld_nf Q.nonneg H' ()) :=
    ext_TS fun ψ z => by
      rw [Dop_sum]
      change fderiv ℝ ψ.1 z (u.map fun b => nf n b z).sum = fderiv ℝ ψ.1 z (nf (fun _ : Unit => nS n u) () z)
      rw [sum_nf]; rfl
  rw [e]
  exact sandwich Q H' γ ()

end fields

end RTS.EpoCoef
