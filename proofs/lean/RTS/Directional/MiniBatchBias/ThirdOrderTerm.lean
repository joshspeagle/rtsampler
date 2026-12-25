import RTS.Directional.MiniBatchStep.PalindromicKernel

/-!
# The third-order term of the palindromic step (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.BiasTerm

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep

section algebra
variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The contribution of one batch to the third-order term. -/
theorem one_batch {B P E F : R} (h1 : P * B = B * P) (h2 : B * E = E * B + F) :
    (1 / 6 : ℝ) • ((B + P) * (B + P) * (B + P)) + E * (B + P) - (1 / 6 : ℝ) • (B * B * B) -
      (1 / 2 : ℝ) • (B * ((1 / 2 : ℝ) • ((B + P) * (B + P)) + E - (1 / 2 : ℝ) • (B * B)) +
        ((1 / 2 : ℝ) • ((B + P) * (B + P)) + E - (1 / 2 : ℝ) • (B * B)) * B) =
      (1 / 6 : ℝ) • (P * P * P) + E * P - (1 / 2 : ℝ) • F - (1 / 2 : ℝ) • (B * B * P) := by
  have h3 : ∀ x, P * (B * x) = B * (P * x) := fun x => by rw [← mul_assoc, h1, mul_assoc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, h2, h3]
  module

variable {β : Type*} [Fintype β]

theorem batches (w : β → ℝ) (w1 : ∑ b, w b = 1) {B : R} {P E F : β → R} (h0 : ∑ b, w b • P b = 0)
    (h1 : ∀ b, P b * B = B * P b) (h2 : ∀ b, B * E b = E b * B + F b) :
    (∑ b, w b • ((1 / 6 : ℝ) • ((B + P b) * (B + P b) * (B + P b)) + E b * (B + P b))) -
      (1 / 6 : ℝ) • (B * B * B) -
      (1 / 2 : ℝ) • (B * ((∑ b, w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) + E b)) - (1 / 2 : ℝ) • (B * B)) +
        ((∑ b, w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) + E b)) - (1 / 2 : ℝ) • (B * B)) * B) =
      ∑ b, w b • ((1 / 6 : ℝ) • (P b * P b * P b) + E b * P b - (1 / 2 : ℝ) • F b) := by
  have c : ∀ x : R, x = ∑ b, w b • x := fun x => by rw [← sum_smul, w1, one_smul]
  have z : ∑ b, w b • ((1 / 2 : ℝ) • (B * B * P b)) = 0 := by
    have : ∀ b, w b • ((1 / 2 : ℝ) • (B * B * P b)) = (1 / 2 : ℝ) • (B * B * (w b • P b)) := fun b => by
      rw [mul_smul_comm, smul_comm]
    simp only [this]
    rw [← smul_sum, ← mul_sum, h0, mul_zero, smul_zero]
  have e : (∑ b, w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) + E b)) - (1 / 2 : ℝ) • (B * B) =
      ∑ b, w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) + E b - (1 / 2 : ℝ) • (B * B)) := by
    conv_lhs => rw [c ((1 / 2 : ℝ) • (B * B))]
    rw [← sum_sub_distrib]; exact sum_congr rfl fun b _ => (smul_sub _ _ _).symm
  rw [e]
  conv_lhs => rw [c ((1 / 6 : ℝ) • (B * B * B))]
  rw [mul_sum, sum_mul, ← sum_add_distrib, smul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  have : ∀ b, w b • ((1 / 6 : ℝ) • ((B + P b) * (B + P b) * (B + P b)) + E b * (B + P b)) -
      w b • ((1 / 6 : ℝ) • (B * B * B)) - (1 / 2 : ℝ) • (B * (w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) +
        E b - (1 / 2 : ℝ) • (B * B))) + (w b • ((1 / 2 : ℝ) • ((B + P b) * (B + P b)) +
        E b - (1 / 2 : ℝ) • (B * B))) * B) =
      w b • ((1 / 6 : ℝ) • (P b * P b * P b) + E b * P b - (1 / 2 : ℝ) • F b) -
        w b • ((1 / 2 : ℝ) • (B * B * P b)) := fun b => by
    rw [← smul_sub (w b) ((1 / 6 : ℝ) • (P b * P b * P b) + E b * P b - (1 / 2 : ℝ) • F b),
      ← one_batch (h1 b) (h2 b), mul_smul_comm, smul_mul_assoc]
    module
  simp only [this]
  rw [sum_sub_distrib, z, sub_zero]

end algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {hV : ∀ z, 0 ≤ V z} {Cv : ℝ}

section second
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two derivatives along fields. -/
theorem fderiv_along {φ : F → ℝ} {Y : F → F} (hφ : ContDiff ℝ ∞ φ) (hY : ContDiff ℝ ∞ Y) (z c : F) :
    fderiv ℝ (fun y => fderiv ℝ φ y (Y y)) z c =
      fderiv ℝ (fderiv ℝ φ) z c (Y z) + fderiv ℝ φ z (fderiv ℝ Y z c) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ Y z := (hY.differentiable (by simp)).differentiableAt
  rw [fderiv_clm_apply h1 h2]
  simp [add_comm]

/-- A field constant along `c` has no derivative there. -/
theorem fderiv_froz {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Y : F → G} (hY : ContDiff ℝ ∞ Y)
    {z c : F} (h : ∀ t : ℝ, Y (z + t • c) = Y z) : fderiv ℝ Y z c = 0 := by
  rw [← ((hY.differentiable (by simp)).differentiableAt (x := z)).lineDeriv_eq_fderiv, lineDeriv]
  simp [h]

end second

theorem along_two {φ : E × E → ℝ} {X Y : E × E → E × E} (hφ : SC V φ) (hY : SC V Y) (z : E × E) :
    along X (along Y φ) z =
      fderiv ℝ (fderiv ℝ φ) z (X z) (Y z) + fderiv ℝ φ z (fderiv ℝ Y z (X z)) := fderiv_along hφ.1 hY.1 z (X z)

theorem ext_TS {S T : Module.End ℝ (TS hV Γ)} (h : ∀ (φ : TS hV Γ) z, (S φ).1 z = (T φ).1 z) : S = T :=
  LinearMap.ext fun φ => Subtype.ext (funext fun z => h φ z)

/-- The commutator of derivatives along fields. -/
theorem Dop_comm {X Y W : E × E → E × E} (hX : Fld V Γ X) (hY : Fld V Γ Y) (hW : Fld V Γ W)
    (h : ∀ z, fderiv ℝ Y z (X z) = fderiv ℝ X z (Y z) + W z) :
    (Dop hX * Dop hY : Module.End ℝ (TS hV Γ)) = Dop hY * Dop hX + Dop hW := ext_TS fun φ z => by
  change along X (along Y φ.1) z = along Y (along X φ.1) z + along W φ.1 z
  rw [along_two φ.2.1 hY.sc, along_two φ.2.1 hX.sc, h, map_add, along]
  have := (φ.2.1.1.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  rw [this.eq (X z) (Y z)]; ring

theorem Dop_add {X Y W : E × E → E × E} (hX : Fld V Γ X) (hY : Fld V Γ Y) (hW : Fld V Γ W)
    (h : ∀ z, W z = X z + Y z) : (Dop hW : Module.End ℝ (TS hV Γ)) = Dop hX + Dop hY := ext_TS fun φ z => by
  change fderiv ℝ φ.1 z (W z) = fderiv ℝ φ.1 z (X z) + fderiv ℝ φ.1 z (Y z)
  rw [h, map_add]

theorem sum_TS {ι : Type*} (u : Finset ι) (w : ι → ℝ) (T : ι → Module.End ℝ (TS hV Γ)) (φ : TS hV Γ)
    (z : E × E) : ((∑ i ∈ u, w i • T i) φ).1 z = ∑ i ∈ u, w i • (T i φ).1 z := by
  classical
  induction u using Finset.induction_on with
  | empty => rfl
  | insert a u ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]; rfl

section noise
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {s : E → E} {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ}

/-- The noise field and the drag on the score. -/
def nf (n : β → E → E) (b : β) (z : E × E) : E × E := (0, n b z.1)
noncomputable def sf (s : E → E) (S : β → E → E →L[ℝ] E) (b : β) (z : E × E) : E × E :=
  (0, (-(1 / 2 : ℝ)) • S b z.1 (s z.1))

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem fld_nf (hV : ∀ z, 0 ≤ V z) (H : Noise V Γ s n S ν Kh h₀ R) (b : β) : Fld V Γ (nf n b) :=
  ⟨SC.up hV (H.scn b), fun g hg z => by simp [nf, H.pn b g hg]⟩

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem fld_sf (hV : ∀ z, 0 ≤ V z) (H : Noise V Γ s n S ν Kh h₀ R) (b : β) : Fld V Γ (sf s S b) :=
  ⟨SC.up hV ((SC.app (H.scS b) H.scs).smul _), fun g hg z => by simp [sf, H.pS b g hg, H.ps g hg]⟩

theorem w_sum : ∑ b, ν.real {b} = 1 := by
  rw [sum_measureReal_singleton, coe_univ, probReal_univ]

/-- The first and second orders of the kick on test functions. -/
noncomputable def K2 (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 2 : ℝ) • (Dop (fld_ka Q.nonneg H b) * Dop (fld_ka Q.nonneg H b)) + Dop (fld_kb Q H b))

noncomputable def K3 (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 6 : ℝ) • (Dop (fld_ka Q.nonneg H b) * Dop (fld_ka Q.nonneg H b) *
    Dop (fld_ka Q.nonneg H b)) + Dop (fld_kb Q H b) * Dop (fld_ka Q.nonneg H b))

/-- The noise part of the second order. -/
noncomputable def NN (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) : Module.End ℝ (TS Q.nonneg Γ) :=
  K2 Q H - (1 / 2 : ℝ) • (Dop (fld_kf Q.nonneg H) * Dop (fld_kf Q.nonneg H))

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem mean_field (H : Noise V Γ s n S ν Kh h₀ R) (L : E × E →L[ℝ] ℝ) (z : E × E) :
    ∑ b, ν.real {b} • L (nf n b z) = 0 := by
  have : ∀ b, ν.real {b} • L (nf n b z) = (L.comp (ContinuousLinearMap.inr ℝ E E)) (ν.real {b} • n b z.1) :=
    fun b => by rw [map_smul]; rfl
  simp only [this]; rw [← _root_.map_sum, H.mean, map_zero]

omit [MeasurableSingletonClass β] [IsProbabilityMeasure ν] in
theorem mean_nf (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) :
    ∑ b, ν.real {b} • (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ)) = 0 := ext_TS fun φ z => by
  rw [sum_TS]; exact mean_field H (fderiv ℝ φ.1 z) z

theorem rep_kick (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) :
    Rep3 Q.nonneg Γ (tK s n S ν) (Dop (fld_kf Q.nonneg H), K2 Q H, K3 Q H) := by
  refine ⟨fun φ => funext fun z => ?_, fun φ => funext fun z => ?_, fun φ => funext fun z => ?_⟩
  · change ∑ b, ν.real {b} • fderiv ℝ φ.1 z (ka s n b z) = fderiv ℝ φ.1 z (kf s z)
    have e : ∀ b, ka s n b z = kf s z + nf n b z := fun b => by simp [ka, kf, nf]
    simp only [e, map_add, smul_add]
    rw [sum_add_distrib, mean_field H, add_zero, ← sum_smul, w_sum, one_smul]
  · rw [show (K2 Q H φ).1 z = _ from sum_TS _ _ _ φ z]; rfl
  · rw [show (K3 Q H φ).1 z = _ from sum_TS _ _ _ φ z]; rfl

/-- The third-order term of the noise, as an operator. -/
noncomputable def TT (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) : Module.End ℝ (TS Q.nonneg Γ) :=
  ∑ b, ν.real {b} • ((1 / 6 : ℝ) • (Dop (fld_nf Q.nonneg H b) * Dop (fld_nf Q.nonneg H b) *
    Dop (fld_nf Q.nonneg H b)) + Dop (fld_kb Q H b) * Dop (fld_nf Q.nonneg H b) -
      (1 / 2 : ℝ) • Dop (fld_sf Q.nonneg H b))

theorem T1_eq (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) :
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

end noise

end RTS.BiasTerm
