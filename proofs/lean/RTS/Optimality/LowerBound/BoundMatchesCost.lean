import RTS.Optimality.LowerBound.BoundSmallestNoise
import RTS.Optimality.PositionCovariance.PositionCovStatements
import RTS.Optimality.LowerBound.BoundSequences

/-!
# The cost of Algorithm 2 and the lower bound contain the same number (paper: `thm:optimal`)

The error of one score has the covariance `σ₁² Σ(x)` with `σ₁² = 2 B γn / h`. The matrix `Σ(x)` is uniformly positive, and its derivatives are
bounded. `val U f Σ⁻¹` is the constant of `OptField`.
* `upper`: without a refresh, the number of gradients of single data points times the mean squared error is at most `σ₁² (val U f Σ⁻¹ + ε)`,
  for every friction `γn ≥ Γ(ε)`, a small step `h`, a long time `T = k h` and a small `T h ^ j`.
* `V_eq`: the value of the information bound for normal errors with the covariance `σ₁² Σ(x)` is `σ₁² val U f Σ⁻¹`.
* `lower`: the resulting bound for every sequence of methods whose points follow the target. `exists_root` gives the matrices `A(x)` with
  `A(x) A(x)ᵀ = σ₁² Σ(x)`.
* `every_friction`: the constant of the algorithm is at least `val U f Σ⁻¹` at every friction `γr + γn Σ(x)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.OptAll

open StepExpansion ExplGrad DuoMatrix InfoValue OptField InfoOracle InfoLimit ChainStep StepSplitting TavgAlgo CutSharp BatchVar StrnAlgo CovaAlgo
open InfoMain (V V_of_isLUB)
open InfoDirection (info)
open OverDeriv (Cx)
open HypoBoch (test_cx)
open FricDefs (fr)
open FripRoot (Csp factor)
open ExplThird (tri)
open GrowExpand (Nz)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U f : E → ℝ} {s : E → E} {S P : E → E →L[ℝ] E} {g₀ Λ σ₁ : ℝ}

/-- The matrix `P(x)` is the inverse of `Σ(x)`. -/
theorem inverse_eq (C : Cov S P g₀ Λ) (x : E) : Ring.inverse (S x) = P x := by
  have a : S x * P x = 1 := by ext b; exact C.inv x b
  have b : P x * S x = 1 := by
    ext b
    refine ext_inner_left ℝ fun c => ?_
    change ⟪c, P x (S x b)⟫ = ⟪c, b⟫
    rw [C.symm, C.sym, C.inv, real_inner_comm]
  exact Ring.inverse_unit ⟨S x, P x, a, b⟩

/-- The covariance of the errors satisfies the conditions of `OptField`. -/
theorem cov_data {ι : Type*} [Fintype ι] {w' : ι → ℝ} {ξ : ι → E → E} (hξ : ∀ i, BD (ξ i)) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫) : ∃ Λ, Cov (cov w' ξ) (fun x => Ring.inverse (cov w' ξ x)) g₀ Λ := by
  obtain ⟨P, bP, hP⟩ := FripEx.inverse (bd_cov (w := w') hξ) g0 lo
  obtain ⟨Λ, hΛ⟩ := (bd_cov (w := w') hξ).2 0
  have C : Cov (cov w' ξ) P g₀ Λ := ⟨g0, bd_cov hξ, bP.1, fun x a b => cov_symm w' ξ x a b, lo, fun x => by simpa using hΛ x, hP⟩
  refine ⟨Λ, ?_⟩
  rw [show (fun x => Ring.inverse (cov w' ξ x)) = P from funext (inverse_eq C)]
  exact C

/-- **A root of the covariance** that is continuous and invertible. -/
theorem exists_root (C : Cov S P g₀ Λ) (σ0 : 0 < σ₁) :
    ∃ A : E → E →L[ℝ] E, Continuous A ∧ (∀ x, IsUnit (A x)) ∧ ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = σ₁ ^ 2 • S x a := by
  obtain ⟨Q, R, bQ, -, hR, e⟩ := factor C.bS C.sym C.g0 C.lo
  obtain ⟨i, hi⟩ : ∃ i : E ≃ₗᵢ[ℝ] Csp E, i = (stdOrthonormalBasis ℝ E).repr := ⟨_, rfl⟩
  refine ⟨fun x => σ₁ • (Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E)), ?_, fun x => ?_, fun x a => ?_⟩
  · exact (bQ.1.continuous.clm_comp continuous_const).const_smul σ₁
  · have sur : Function.Surjective (σ₁ • (Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E))) := fun a =>
      ⟨i.symm (R x (σ₁⁻¹ • a)), by simp [hR, smul_smul, σ0.ne']⟩
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨(LinearMap.injective_iff_surjective (f := (σ₁ • (Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E)) : E →L[ℝ] E).toLinearMap)).mpr sur, sur⟩
  · have q : S x a = Q x (ContinuousLinearMap.adjoint (Q x) a) := by rw [← e]; rfl
    have k : i (ContinuousLinearMap.adjoint (Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E)) a) = ContinuousLinearMap.adjoint (Q x) a := by
      refine ext_inner_left ℝ fun c => ?_
      obtain ⟨b, rfl⟩ := i.surjective c
      rw [i.inner_map_map, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; rfl
    have ad : ContinuousLinearMap.adjoint (σ₁ • (Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E))) =
        σ₁ • ContinuousLinearMap.adjoint (Q x ∘L (i.toContinuousLinearEquiv : E →L[ℝ] Csp E)) := by
      rw [map_smulₛₗ]; rfl
    rw [ad, q, ← k]
    simp only [smul_apply, map_smul, ContinuousLinearMap.comp_apply, smul_smul, sq]
    rfl

/-- The information of one datum is the form of the inverse covariance. -/
theorem info_eq (C : Cov S P g₀ Λ) {A : E → E →L[ℝ] E} (iA : ∀ x, IsUnit (A x)) (σ0 : 0 < σ₁)
    (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = σ₁ ^ 2 • S x a) (ψ : E → ℝ) (x : E) :
    info A ψ x = (σ₁ ^ 2)⁻¹ * ⟪gradient ψ x, P x (gradient ψ x)⟫ := by
  obtain ⟨g, hg⟩ : ∃ g, g = gradient ψ x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Ring.inverse (A x) g := ⟨_, rfl⟩
  have e1 : A x b = g := by
    have h := congrArg (fun B : E →L[ℝ] E => B g) (Ring.mul_inverse_cancel _ (iA x))
    rw [hb]; exact h
  have inj : Function.Injective (A x) := ((ContinuousLinearMap.isUnit_iff_bijective).mp (iA x)).1
  have e2 : ContinuousLinearMap.adjoint (A x) (P x g) = σ₁ ^ 2 • b := inj (by rw [hA, C.inv, map_smul, e1])
  have e3 : ⟪g, P x g⟫ = σ₁ ^ 2 * ‖b‖ ^ 2 := by
    conv_lhs => rw [← e1]
    rw [← ContinuousLinearMap.adjoint_inner_right, e1, e2, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [info, ← hg, ← hb, e3, inv_mul_cancel_left₀ (by positivity)]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The value of the information bound** for normal errors with the covariance `σ₁² Σ(x)`. -/
theorem V_eq (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {A : E → E →L[ℝ] E} (iA : ∀ x, IsUnit (A x)) (σ0 : 0 < σ₁)
    (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = σ₁ ^ 2 • S x a) : V A U f = ENNReal.ofReal (σ₁ ^ 2 * val U f P) := by
  have q0 : 0 < σ₁ ^ 2 := by positivity
  have e : ∀ ψ : E → ℝ, ∫ x, info A ψ x ∂(volume.tilted fun x => -U x) = (σ₁ ^ 2)⁻¹ * frm U P ψ ψ := fun ψ => by
    rw [frm, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => info_eq C iA σ0 hA ψ x)
  have d : ∀ c F : ℝ, c ^ 2 / ((σ₁ ^ 2)⁻¹ * F) = σ₁ ^ 2 * (c ^ 2 / F) := fun c F => by
    rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
  refine le_antisymm (iSup₂_le fun ψ hψ => ENNReal.ofReal_le_ofReal ?_) ?_
  · have h : 0 < frm U P ψ ψ := by
      have := hψ.2.2; rw [e] at this; exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
    rw [e, d]
    refine mul_le_mul_of_nonneg_left ?_ q0.le
    rw [div_le_iff₀ h]
    exact le_val T C hf ⟨hψ.1, hψ.2.1⟩
  · refine le_of_forall_lt fun c hc => ?_
    have c1 : c ≠ ⊤ := (hc.trans ENNReal.ofReal_lt_top).ne
    have h := (ENNReal.lt_ofReal_iff_toReal_lt c1).mp hc
    have v0 : 0 < val U f P := by
      have : 0 < σ₁ ^ 2 * val U f P := ENNReal.toReal_nonneg.trans_lt h
      exact (pos_iff_pos_of_mul_pos this).mp q0
    have ne : {v | ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ v = cov[f, ψ; volume.tilted fun x => -U x] ^ 2 / frm U P ψ ψ}.Nonempty := by
      by_contra k
      rw [Set.not_nonempty_iff_eq_empty] at k
      rw [OptField.val, k, Real.sSup_empty] at v0
      exact lt_irrefl _ v0
    obtain ⟨_, ⟨ψ, hψ, F0, rfl⟩, hv⟩ := exists_lt_of_lt_csSup ne (show (σ₁ ^ 2)⁻¹ * c.toReal < val U f P by
      rwa [inv_mul_lt_iff₀ q0])
    refine ((ENNReal.lt_ofReal_iff_toReal_lt c1).mpr ?_).trans_le
      (le_iSup₂ (f := fun (ψ : E → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, info A ψ x ∂volume.tilted fun x => -U x) =>
        ENNReal.ofReal (cov[f, ψ; volume.tilted fun x => -U x] ^ 2 / ∫ x, info A ψ x ∂volume.tilted fun x => -U x)) ψ
        ⟨hψ.1, hψ.2, by rw [e]; positivity⟩)
    rw [e, d]
    rwa [inv_mul_lt_iff₀ q0] at hv

/-- **The lower bound.** The scores of single data have normal errors with the covariance `A(x) A(x)ᵀ = σ₁² Σ(x)`. For every sequence of methods
whose points follow the target, `n` times the largest mean squared error over the targets at a distance of order `n^(-1/2)` has a lower limit of at
least `σ₁² val U f Σ⁻¹`, in the supremum over the directions `ψ`. -/
theorem lower (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {A : E → E →L[ℝ] E} (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (σ0 : 0 < σ₁)
    (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = σ₁ ^ 2 • S x a) {M : ℕ → Method.{u, v} E}
    (hM : Follow (T.smooth.of_le (by simp)) cA iA M) :
    ENNReal.ofReal (σ₁ ^ 2 * val U f P) ≤ ⨆ (ψ : E → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ) (c : ℝ) (_ : 0 < c),
      liminf (fun n : ℕ => worst (T.smooth.of_le (by simp)) (h.1.of_le (by simp)) cA iA f c n (M n)) atTop := by
  have := T.prob
  rw [← V_eq T C hf iA σ0 hA]
  exact samplers _ T.integrable ((T.mem (test_cx hf)).integrable one_le_two) _ _ hM

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]
variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {κ : ℝ} {ξ : ι → E → E} {j : ℕ}

/-- **The cost of Algorithm 2** when the batch noise supplies all of the friction. `Σ(x) = cov w' ξ x` is uniformly positive, and the error of one
score has the covariance `(2 B γn / h) Σ(x)`. -/
theorem upper {w' : ι → ℝ} (T : Target U s) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w' i) (w1 : ∑ i, w' i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w' i • ξ i x = 0)
    (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫) (hν : ∀ b, ν.real {b} = pp (pr w') b)
    (hj : j = 1 ∨ j = 2 ∧ ∀ x e u, tri w' (fun i => ξ i x) e u = 0)
    (hf : Cx f) {p : ℕ} {A : ℝ} (hA : ∀ x, |f x| ≤ A * (1 + ‖x‖ ^ 2) ^ p) (z₀ : E × E) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn : ℝ, Γ ≤ γn → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ k : ℕ, 0 < k → 1 ≤ δ * (k * h) →
      k * h * h ^ j ≤ δ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (u : ℕ → Ω → ((J → ι) × (J → ι)) × E) (z : ℕ → Ω → E × E),
        Run Q ℱ (fun i y => s y + loud J γn ξ h i y) ν h 0 κ (dirac z₀) u z →
        k * (2 * Fintype.card J) *
            ∫ o, ((∑ i ∈ range k, f (z (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂Q ≤
          2 * (2 * Fintype.card J) * γn / h * (val U f (fun x => Ring.inverse (cov w' ξ x)) + ε) := by
  obtain ⟨Λ, C⟩ := cov_data hξ g0 lo
  obtain ⟨F, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨X, sX, l, b⟩ := field T C hf (half_pos ε0)
  obtain ⟨Γ, Γ0, H⟩ := CovaCost.optimal.{w} T.smooth T.grad hs α0 inw κ0 hN w0 w1 hξ m0 g0 lo hν
    (CovaMain.poisson_batch T.smooth T.grad hs α0 inw w0 hξ g0 lo) hj (test_cx hf) hA sX l z₀ (half_pos ε0)
  refine ⟨Γ, Γ0, fun γn hγ => ?_⟩
  obtain ⟨δ, δ0, c⟩ := H γn hγ
  refine ⟨δ, δ0, fun h h0 hh k hk c1 c2 {Ω m0} Q _ ℱ u z hR => (c h h0 hh k hk c1 c2 Q ℱ u z hR).trans ?_⟩
  have G0 : 0 < γn := Γ0.trans_le hγ
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

omit [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] [DecidableEq J] [Fintype J] in
/-- **No friction gives a smaller constant.** `φ` solves the kinetic Poisson equation with the friction matrix `γr + γn Σ(x)`. The cost of the
algorithm in units of `σ₁²` is `E [∇_v φ · (γr / γn + Σ) ∇_v φ]`, and it is at least `val U f Σ⁻¹`. -/
theorem every_friction {w' : ι → ℝ} (T : Target U s) (hξ : ∀ i, BD (ξ i)) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, cov w' ξ x a⟫) (hf : Cx f) {γr γn : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) {φ : E × E → ℝ}
    (t : Test (Nz : E × E → ℝ) {0} φ) (e : ∀ z, genM s (fric w' ξ γr γn) φ z = f z.1 - ∫ y, f y ∂volume.tilted fun x => -U x) :
    γn * val U f (fun x => Ring.inverse (cov w' ξ x)) ≤
      ∫ z, ⟪gv φ z, fric w' ξ γr γn z.1 (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := by
  obtain ⟨Λ, C⟩ := cov_data hξ g0 lo
  have V0 : ∀ z : E × E, 0 ≤ Nz z := (ExplSize.quadN (E := E)).nonneg
  have bG : BD (fric w' ξ γr γn) := (BD.const _).add ((bd_cov hξ).smul γn)
  have k := le_energy T C hf (BlkAlgo.SC_bd bG) t e
  have sv := SC_gv V0 t.1
  have i1 : Integrable (fun z : E × E => ⟪gv φ z, cov w' ξ z.1 (gv φ z)⟫) ((volume.tilted fun x => -U x).prod (stdGaussian E)) :=
    T.prd.int _ (ExplGrad.SC_inner V0 sv (SC.app (BlkAlgo.SC_bd (bd_cov hξ)) sv))
  have i2 : Integrable (fun z : E × E => ⟪gv φ z, fric w' ξ γr γn z.1 (gv φ z)⟫) ((volume.tilted fun x => -U x).prod (stdGaussian E)) :=
    T.prd.int _ (ExplGrad.SC_inner V0 sv (SC.app (BlkAlgo.SC_bd bG) sv))
  refine (mul_le_mul_of_nonneg_left k g2.le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (i1.const_mul γn) i2 fun z => ?_
  simp only [fric, _root_.add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have : 0 ≤ γr * ‖gv φ z‖ ^ 2 := by positivity
  linarith

end RTS.OptAll
