import RTS.Directional.MiniBatchStep.RefreshThirdOrder

/-!
# The palindromic step (paper: `thm:minibatch`)

Half a refresh, half a drift, the random kick, half a drift, half a refresh. The expansion of the
composition, and its third-order term relative to the step without noise.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StepSplitting

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion

section algebra
variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Composition of expansions in an algebra: first `a`, then `b`. -/
def tr (a b : R × R × R) : R × R × R :=
  (a.1 + b.1, a.2.1 + a.1 * b.1 + b.2.1, a.2.2 + a.2.1 * b.1 + a.1 * b.2.1 + b.2.2)

/-- The expansion of an exponential. -/
noncomputable def ex (a : R) : R × R × R := (a, (1 / 2 : ℝ) • (a * a), (1 / 6 : ℝ) • (a * a * a))

def pal (o a k : R × R × R) : R × R × R := tr (tr (tr (tr o a) k) a) o

theorem pal_one (O A B k₂ k₃ : R) : (pal (ex O) (ex A) (B, k₂, k₃)).1 = (2 : ℝ) • O + (2 : ℝ) • A + B := by
  simp only [pal, tr, ex]; module

theorem pal_two (O A B k₂ k₃ : R) : (pal (ex O) (ex A) (B, k₂, k₃)).2.1 =
    (1 / 2 : ℝ) • (((2 : ℝ) • O + (2 : ℝ) • A + B) * ((2 : ℝ) • O + (2 : ℝ) • A + B)) +
      (k₂ - (1 / 2 : ℝ) • (B * B)) := by
  simp only [pal, tr, ex, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module

/-- The third-order term relative to the step without noise. -/
theorem pal_three (O A B k₂ k₃ : R) : (pal (ex O) (ex A) (B, k₂, k₃)).2.2 =
    (pal (ex O) (ex A) (ex B)).2.2 +
      (1 / 2 : ℝ) • (((2 : ℝ) • O + (2 : ℝ) • A + B) * (k₂ - (1 / 2 : ℝ) • (B * B)) +
        (k₂ - (1 / 2 : ℝ) • (B * B)) * ((2 : ℝ) • O + (2 : ℝ) • A + B)) +
      (k₃ - (1 / 6 : ℝ) • (B * B * B) - (1 / 2 : ℝ) • (B * (k₂ - (1 / 2 : ℝ) • (B * B)) +
        (k₂ - (1 / 2 : ℝ) • (B * B)) * B)) := by
  simp only [pal, tr, ex, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

end algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}

/-- The space of test functions. -/
def TS (hV : ∀ z, 0 ≤ V z) (Γ : Set E) : Submodule ℝ (E × E → ℝ) where
  carrier := {f | Test V Γ f}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun c hc z => by simp only [Pi.add_apply, hf.2 c hc z, hg.2 c hc z]⟩
  zero_mem' := ⟨SC.const hV 0, fun _ _ _ => rfl⟩
  smul_mem' c f hf := ⟨hf.1.smul c, fun a ha z => by simp only [Pi.smul_apply, hf.2 a ha z]⟩

/-- Smooth slow fields invariant under the translations. -/
structure Fld (V : E × E → ℝ) (Γ : Set E) (X : E × E → E × E) : Prop where
  sc : SC V X
  inv : ∀ g ∈ Γ, ∀ z : E × E, X (z + (g, 0)) = X z

variable {hV : ∀ z, 0 ≤ V z}

theorem TS.diff (φ : TS hV Γ) : Differentiable ℝ φ.1 := φ.2.1.1.differentiable (by simp)

/-- The derivative along a field as an operator on test functions. -/
noncomputable def Dop {X : E × E → E × E} (hX : Fld V Γ X) : Module.End ℝ (TS hV Γ) where
  toFun φ := ⟨along X φ.1, φ.2.1.along hX.sc, along_inv φ.2.2 hX.inv⟩
  map_add' φ ψ := by
    refine Subtype.ext (funext fun z => ?_)
    change fderiv ℝ (φ.1 + ψ.1) z (X z) = _
    rw [fderiv_add (TS.diff φ z) (TS.diff ψ z)]; rfl
  map_smul' c φ := by
    refine Subtype.ext (funext fun z => ?_)
    change fderiv ℝ (c • φ.1) z (X z) = _
    rw [fderiv_const_smul (TS.diff φ z)]; rfl

theorem Dop_apply {X : E × E → E × E} (hX : Fld V Γ X) (φ : TS hV Γ) (z : E × E) :
    (Dop hX φ).1 z = along X φ.1 z := rfl

/-- Operators on functions that agree with an endomorphism on test functions. -/
def Rep (hV : ∀ z, 0 ≤ V z) (Γ : Set E) (P : (E × E → ℝ) → E × E → ℝ) (T : Module.End ℝ (TS hV Γ)) : Prop :=
  ∀ φ : TS hV Γ, P φ.1 = (T φ).1

abbrev Tri (E : Type*) := ((E × E → ℝ) → E × E → ℝ) × ((E × E → ℝ) → E × E → ℝ) × ((E × E → ℝ) → E × E → ℝ)

/-- Composition of expansions at the level of functions. -/
def trF (a b : Tri E) : Tri E :=
  (fun φ z => a.1 φ z + b.1 φ z, fun φ z => a.2.1 φ z + a.1 (b.1 φ) z + b.2.1 φ z,
    fun φ z => a.2.2 φ z + a.2.1 (b.1 φ) z + a.1 (b.2.1 φ) z + b.2.2 φ z)

def Rep3 (hV : ∀ z, 0 ≤ V z) (Γ : Set E) (a : Tri E)
    (T : Module.End ℝ (TS hV Γ) × Module.End ℝ (TS hV Γ) × Module.End ℝ (TS hV Γ)) : Prop :=
  Rep hV Γ a.1 T.1 ∧ Rep hV Γ a.2.1 T.2.1 ∧ Rep hV Γ a.2.2 T.2.2

theorem Rep3.tr {a b : Tri E} {S T : Module.End ℝ (TS hV Γ) × Module.End ℝ (TS hV Γ) × Module.End ℝ (TS hV Γ)}
    (ha : Rep3 hV Γ a S) (hb : Rep3 hV Γ b T) : Rep3 hV Γ (trF a b) (StepSplitting.tr S T) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨fun φ => ?_, fun φ => ?_, fun φ => ?_⟩ <;> funext z
  · change a.1 φ.1 z + b.1 φ.1 z = (S.1 φ).1 z + (T.1 φ).1 z
    rw [a1, b1]
  · change a.2.1 φ.1 z + a.1 (b.1 φ.1) z + b.2.1 φ.1 z = (S.2.1 φ).1 z + (S.1 (T.1 φ)).1 z + (T.2.1 φ).1 z
    rw [a2, b2, b1, a1]
  · change a.2.2 φ.1 z + a.2.1 (b.1 φ.1) z + a.1 (b.2.1 φ.1) z + b.2.2 φ.1 z =
      (S.2.2 φ).1 z + (S.2.1 (T.1 φ)).1 z + (S.1 (T.2.1 φ)).1 z + (T.2.2 φ).1 z
    rw [a3, b3, b1, a2, b2, a1]

/-- The palindrome at the level of functions. -/
def palF (o a k : Tri E) : Tri E := trF (trF (trF (trF o a) k) a) o

section fields
variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

theorem dn_apply' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : F → G →L[ℝ] G'} {X : F → G}
    (hL : ContDiff ℝ ∞ L) (hX : ContDiff ℝ ∞ X) (k : ℕ) (z : F) :
    dn k (fun y => L y (X y)) z ≤ (k + 1) * 2 ^ k * (dn k L z * dn k X z) :=
  dn_bilinear (ContinuousLinearMap.id ℝ (G →L[ℝ] G')) ContinuousLinearMap.norm_id_le hL hX k z

theorem SC.app {L : E × E → G →L[ℝ] G'} {X : E × E → G} (hL : SC V L) (hX : SC V X) :
    SC V fun z => L z (X z) :=
  ⟨hL.1.clm_apply hX.1, fun k => (((hL.2 k).mul (hX.2 k)).const_mul ((k + 1) * 2 ^ k)).mono fun z => by
    have a := dn_nonneg k L z
    have b := dn_nonneg k X z
    rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (by positivity)]
    exact dn_apply' hL.1 hX.1 k z⟩

theorem SC.clm (hV : ∀ z, 0 ≤ V z) (L : G →L[ℝ] G') {X : E × E → G} (hX : SC V X) :
    SC V fun z => L (X z) := SC.app (SC.const hV L) hX

/-- A field in the velocity. -/
theorem SC.up (hV : ∀ z, 0 ≤ V z) {X : E × E → E} (hX : SC V X) : SC V fun z => ((0 : E), X z) :=
  SC.clm hV (ContinuousLinearMap.inr ℝ E E) hX

end fields

/-- The field of half a drift. -/
noncomputable def dr (z : E × E) : E × E := ((1 / 2 : ℝ) • z.2, 0)

/-- The field of the full-gradient kick. -/
def kf (s : E → E) (z : E × E) : E × E := (0, s z.1)

variable {β : Type*}

/-- The first and second-order fields of the random kick. -/
def ka (s : E → E) (n : β → E → E) (b : β) (z : E × E) : E × E := (0, s z.1 + n b z.1)
noncomputable def kb (S : β → E → E →L[ℝ] E) (b : β) (z : E × E) : E × E := (0, (-(1 / 2 : ℝ)) • S b z.1 z.2)

/-- The random kick: score `s`, batch noise `n`, estimated covariance `S`, damping `Kh`. -/
structure Noise [Fintype β] [MeasurableSpace β] (V : E × E → ℝ) (Γ : Set E) (s : E → E) (n : β → E → E)
    (S : β → E → E →L[ℝ] E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (h₀ R : ℝ) : Prop where
  R0 : 0 ≤ R
  scs : SC V fun z : E × E => s z.1
  scn : ∀ b, SC V fun z : E × E => n b z.1
  scS : ∀ b, SC V fun z : E × E => S b z.1
  ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x
  pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x
  pS : ∀ b, ∀ g ∈ Γ, ∀ x, S b (x + g) = S b x
  bs : ∀ z : E × E, ‖s z.1‖ ^ 2 ≤ R * (1 + V z)
  bn : ∀ b x, ‖n b x‖ ≤ R
  bS : ∀ b x, ‖S b x‖ ≤ R
  mean : ∀ x, ∑ b, ν.real {b} • n b x = 0
  cov : ∀ x w, ∑ b, ν.real {b} • S b x w = ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x
  damp : ∀ h, 0 < h → h ≤ h₀ → ∀ b x, ‖Kh h b x - (1 - (h ^ 2 / 2) • S b x)‖ ≤ R * h ^ 4
  mK : ∀ h b, Continuous (Kh h b)

/-- The maps of half a drift and of the kick. -/
noncomputable def drF (h : ℝ) (p : (E × E) × Unit) : E × E := (p.1.1 + (h / 2) • p.1.2, p.1.2)
noncomputable def kF (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (h : ℝ) (p : (E × E) × β) :
    E × E := (p.1.1, Kh h p.2 p.1.1 p.1.2 + h • (s p.1.1 + n p.2 p.1.1))

variable {Cv : ℝ}

theorem fld_dr (Q : Quad V Cv) : Fld V Γ (dr : E × E → E × E) := by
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

theorem fld_vel [FiniteDimensional ℝ E] (Q : Quad V Cv) : Fld V Γ (velF : E × E → E × E) :=
  ⟨SC_vel Q, fun g _ z => by simp [velF]⟩

theorem fld_const (hV : ∀ z, 0 ≤ V z) (c : E × E) : Fld V Γ fun _ => c := ⟨SC.const hV c, fun _ _ _ => rfl⟩

section noise
variable [Fintype β] [MeasurableSpace β] {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E}
  {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ}

theorem fld_kf (hV : ∀ z, 0 ≤ V z) (H : Noise V Γ s n S ν Kh h₀ R) : Fld V Γ (kf s) :=
  ⟨SC.up hV H.scs, fun g hg z => by simp [kf, H.ps g hg]⟩

theorem fld_ka (hV : ∀ z, 0 ≤ V z) (H : Noise V Γ s n S ν Kh h₀ R) (b : β) : Fld V Γ (ka s n b) :=
  ⟨SC.up hV (H.scs.add (H.scn b)), fun g hg z => by simp [ka, H.ps g hg, H.pn b g hg]⟩

theorem SC_snd (Q : Quad V Cv) : SC V fun z : E × E => z.2 :=
  SC_linear Q.nonneg (ContinuousLinearMap.snd ℝ E E) (slow_sq Q.nonneg Q.C0 fun z => Q.vel z)

theorem fld_kb (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) (b : β) : Fld V Γ (kb S b) :=
  ⟨SC.up Q.nonneg ((SC.app (H.scS b) (SC_snd Q)).smul _), fun g hg z => by simp [kb, H.pS b g hg]⟩

/-- The velocity directions, and the position directions. -/
def velN (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Submodule ℝ (E × E) :=
  LinearMap.ker (LinearMap.fst ℝ E E)
def posN (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Submodule ℝ (E × E) :=
  LinearMap.ker (LinearMap.snd ℝ E E)

theorem norm_up (x : E) : ‖((0 : E), x)‖ = ‖x‖ := by simp [Prod.norm_def]

theorem fields_kick (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) :
    Fields V Γ (velN E) (ka s n) (kb S) (2 * R + 2 * R ^ 2 + R ^ 2 * Cv) := by
  have R0 := H.R0
  have C0 := Q.C0
  refine ⟨by positivity, fun b => (fld_ka Q.nonneg H b).sc, fun b => (fld_kb Q H b).sc,
    fun b => (fld_ka Q.nonneg H b).inv, fun b => (fld_kb Q H b).inv, fun b z => rfl, fun b z => rfl,
    fun b z w hw => ?_, fun b z => ?_, fun b z => ?_⟩
  · have : w.1 = 0 := hw
    simp [ka, this]
  · have v := Q.nonneg z
    rw [ka, norm_up]
    have a := H.bs z
    have c := H.bn b z.1
    calc _ ≤ (‖s z.1‖ + ‖n b z.1‖) ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * ‖s z.1‖ ^ 2 + 2 * ‖n b z.1‖ ^ 2 := by nlinarith [sq_nonneg (‖s z.1‖ - ‖n b z.1‖)]
      _ ≤ 2 * (R * (1 + V z)) + 2 * R ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg R) v, mul_nonneg (mul_nonneg (sq_nonneg R) C0) (by linarith : 0 ≤ 1 + V z)]
  · have v := Q.nonneg z
    rw [kb, norm_up, norm_smul]
    have a : ‖S b z.1 z.2‖ ≤ R * ‖z.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact H.bS b z.1)
    have c := Q.vel z
    have e : ‖(-(1 / 2 : ℝ))‖ ≤ 1 := by norm_num
    calc _ ≤ (1 * (R * ‖z.2‖)) ^ 2 := by gcongr
      _ = R ^ 2 * ‖z.2‖ ^ 2 := by ring
      _ ≤ R ^ 2 * (Cv * (1 + V z)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * R + 2 * R ^ 2) (by linarith : 0 ≤ 1 + V z)]

theorem fields_drift (Q : Quad V Cv) :
    Fields V Γ (posN E) (fun _ : Unit => dr) (fun _ _ => (0 : E × E)) Cv := by
  have C0 := Q.C0
  refine ⟨C0, fun _ => (fld_dr (Γ := Γ) Q).sc, fun _ => SC.const Q.nonneg _, fun _ => (fld_dr Q).inv,
    fun _ _ _ _ => rfl, fun _ z => rfl, fun _ z => rfl, fun b z w hw => ?_, fun b z => ?_, fun b z => ?_⟩
  · have : w.2 = 0 := hw
    simp [dr, this]
  · have : ‖dr z‖ ≤ ‖z.2‖ := by
      simp only [dr, Prod.norm_def, norm_zero, norm_smul]
      rw [max_eq_left (by positivity)]; norm_num; linarith [norm_nonneg z.2]
    exact (by gcongr : ‖dr z‖ ^ 2 ≤ ‖z.2‖ ^ 2).trans (Q.vel z)
  · have v := Q.nonneg z
    have := mul_nonneg C0 (by linarith : 0 ≤ 1 + V z)
    exact (by simp : ‖(0 : E × E)‖ ^ 2 = 0).le.trans this

end noise

end RTS.StepSplitting
