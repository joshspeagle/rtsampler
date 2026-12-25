import RTS.Optimality.FrictionMatrix.FrictionMatrixCoefficients
import RTS.Directional.GaussianNoise.TaylorAlongCurve

/-!
# The derivative of one step (paper: `lem:friction-matrix`)

One step maps `(x, v)` to `(x + h v', v')`. Its derivative in the direction `e = (e₁, e₂)` is `(e₁ + h w, w)` with
`w = e₂ + h (Ds(x) e₁ - (DG(x) e₁) v - G(x) e₂) + √(2 h) (DQ(x) e₁) ζ`. So `w - e₂` has small coefficients `wS`.

* `wS_sm`: the coefficients `wS` are in the class `Sm`.
* `chain`: the derivative of `f` after one step, with the directions `(h b, b)` in which the noise acts.
* `chain_co`: the same in the coordinates of the state, with the small coefficients `Sk`.
* `chain_nb`: the same in the directions `nb` of the positions and of the noise, with the small coefficients `Sn`.
* `lg_comp`: a slow function after one step grows slowly in the state and in the noise.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricChain

open FricDefs FricLight FricCoef LogisticBias StepExpansion CurveTaylor DerivNorm ChainBounds
open CutSharp (BD)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ₀ : ℝ}

/-- The friction matrix is bounded with all its derivatives. -/
theorem bd_fr (hQ : BD Q) : BD (fr Q) := by
  let A : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] F) := LinearMap.mkContinuous
    { toFun := fun L => ContinuousLinearMap.adjoint L
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r L => by simp [map_smulₛₗ] } 1 fun L => by
        change ‖ContinuousLinearMap.adjoint L‖ ≤ 1 * ‖L‖
        rw [LinearIsometryEquiv.norm_map, one_mul]
  exact hQ.bil (hQ.clm A) (ContinuousLinearMap.compL ℝ E F E)

omit [FiniteDimensional ℝ E] in
/-- The derivative of the score is bounded with all its derivatives. -/
theorem bd_ds (hs : Force s S) : BD (fderiv ℝ s) :=
  ⟨hs.smooth.fderiv_right (by simp), fun k => ⟨S (k + 1), fun x => by
    rw [norm_iteratedFDeriv_fderiv]; exact hs.bound (k + 1) (by omega) x⟩⟩

/-- The change of the velocity part of the derivative of one step in the direction `e`: the coordinate `b`. -/
noncomputable def wS (s : E → E) (Q : E → F →L[ℝ] E) (e : E × E) (b : Fin (Module.finrank ℝ E)) (h : ℝ) (z : E × E) (ζ : F) : ℝ :=
  ⟪stdOrthonormalBasis ℝ E b, h • (fderiv ℝ s z.1 e.1 - fderiv ℝ (fr Q) z.1 e.1 z.2 - fr Q z.1 e.2) + √(2 * h) • fderiv ℝ Q z.1 e.1 ζ⟫

/-- **The derivative of one step is the identity up to small coefficients.** -/
theorem wS_sm (D : Data U s Q R S α ζ₀) (e : E × E) (b : Fin (Module.finrank ℝ E)) : Sm (wS s Q e b) := by
  let β : E →L[ℝ] ℝ := innerSL ℝ (stdOrthonormalBasis ℝ E b)
  have h1 : BD fun x => β (fderiv ℝ s x e.1) - β (fr Q x e.2) :=
    ((bd_ds D.force).clm (β.comp (ContinuousLinearMap.apply ℝ E e.1))).sub ((bd_fr D.bQ).clm (β.comp (ContinuousLinearMap.apply ℝ E e.2)))
  have h2 : BD fun x => (-1 : ℝ) • β.comp (fderiv ℝ (fr Q) x e.1) :=
    ((bd_fderiv (bd_fr D.bQ)).clm ((ContinuousLinearMap.compL ℝ E E ℝ β).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e.1))).smul (-1)
  have h3 : BD fun x => √2 • β.comp (fderiv ℝ Q x e.1) :=
    ((bd_fderiv D.bQ).clm ((ContinuousLinearMap.compL ℝ F E ℝ β).comp (ContinuousLinearMap.apply ℝ (F →L[ℝ] E) e.1))).smul (√2)
  convert ((Sm.drift (F := F) h1).add (Sm.vel (F := F) h2)).add (Sm.noise h3) using 4 with h z ζ
  simp only [wS, inner_add_right, inner_smul_right, inner_sub_right, sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num), _root_.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, β, innerSL_apply_apply]
  ring

/-- The derivative of the velocity after one step. -/
theorem vl_deriv (D : Data U s Q R S α ζ₀) (h : ℝ) (ζ : F) (z e : E × E) :
    ∃ L : (E × E) →L[ℝ] E, HasFDerivAt (fun z => vlQ s Q h z ζ) L z ∧
      L e = e.2 + (h • (fderiv ℝ s z.1 e.1 - fderiv ℝ (fr Q) z.1 e.1 z.2 - fr Q z.1 e.2) + √(2 * h) • fderiv ℝ Q z.1 e.1 ζ) := by
  have a1 : HasFDerivAt (fun z : E × E => s z.1) ((fderiv ℝ s z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    HasFDerivAt.comp z ((D.force.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt) (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have a2 := (fst_deriv (bd_fr D.bQ) z).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have a3 := (fst_deriv D.bQ z).clm_apply (hasFDerivAt_const ζ z)
  refine ⟨_, ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).add ((a1.sub a2).const_smul h)).add (a3.const_smul (√(2 * h))), ?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add]
  module

/-- **The chain rule for one step.** -/
theorem chain (D : Data U s Q R S α ζ₀) {f : E × E → ℝ} (hf : Differentiable ℝ f) (h : ℝ) (ζ : F) (z e : E × E) :
    DifferentiableAt ℝ (fun z => f (stQ s Q h z ζ)) z ∧ fderiv ℝ (fun z => f (stQ s Q h z ζ)) z e =
      dir (e.1, 0) f (stQ s Q h z ζ) + ∑ b, (⟪stdOrthonormalBasis ℝ E b, e.2⟫ + wS s Q e b h z ζ) *
        dir (h • stdOrthonormalBasis ℝ E b, stdOrthonormalBasis ℝ E b) f (stQ s Q h z ζ) := by
  obtain ⟨L, hL, eL⟩ := vl_deriv D h ζ z e
  have k : HasFDerivAt (fun z => f (stQ s Q h z ζ)) _ z :=
    HasFDerivAt.comp z (hf (stQ s Q h z ζ)).hasFDerivAt (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add (hL.const_smul h)).prodMk hL)
  refine ⟨k.differentiableAt, ?_⟩
  rw [k.fderiv]
  obtain ⟨w, hw⟩ : ∃ w, w = L e := ⟨_, rfl⟩
  have ew : ∑ b, ⟪stdOrthonormalBasis ℝ E b, w⟫ • stdOrthonormalBasis ℝ E b = w := (stdOrthonormalBasis ℝ E).sum_repr' w
  have e1 : (e.1 + h • w, w) = (e.1, (0 : E)) + ∑ b, ⟪stdOrthonormalBasis ℝ E b, w⟫ • (h • stdOrthonormalBasis ℝ E b, stdOrthonormalBasis ℝ E b) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_comm _ h, ← smul_sum]
      rw [ew]
    · rw [Prod.snd_add, Prod.snd_sum]
      simp only [Prod.smul_snd]
      rw [ew, zero_add]
  change fderiv ℝ f (stQ s Q h z ζ) (e.1 + h • L e, L e) = _
  rw [← hw, e1, map_add, _root_.map_sum]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  rw [map_smul, smul_eq_mul, hw, eL, inner_add_right]
  rfl

/-- The small coefficients of the derivative of one step in the coordinates of the state. -/
noncomputable def Sk (s : E → E) (Q : E → F →L[ℝ] E) (κ : Cd E) : Cd E → ℝ → E × E → F → ℝ
  | .inl b => fun h z ζ => h * ((if κ = .inr b then 1 else 0) + wS s Q (bs κ) b h z ζ)
  | .inr b => fun h z ζ => wS s Q (bs κ) b h z ζ

theorem Sk_sm (D : Data U s Q R S α ζ₀) (κ κ' : Cd E) : Sm (Sk s Q κ κ') := by
  have one : Sm fun (h : ℝ) (_ : E × E) (_ : F) => h := by
    have := Sm.drift (F := F) (BD.const (E := E) (1 : ℝ))
    simpa using this
  rcases κ' with b | b
  · have a := (Sm.smul (if κ = .inr b then 1 else 0) one).add (one.mul (wS_sm D (bs κ) b))
    convert a using 4 with h z ζ
    simp only [Sk]; ring
  · exact wS_sm D (bs κ) b

/-- **The chain rule in coordinates.** -/
theorem chain_co (D : Data U s Q R S α ζ₀) {f : E × E → ℝ} (hf : Differentiable ℝ f) (h : ℝ) (ζ : F) (z : E × E) (κ : Cd E) :
    fderiv ℝ (fun z => f (stQ s Q h z ζ)) z (bs κ) =
      dir (bs κ) f (stQ s Q h z ζ) + ∑ κ', Sk s Q κ κ' h z ζ * dir (bs κ') f (stQ s Q h z ζ) := by
  rw [(chain D hf h ζ z (bs κ)).2]
  obtain ⟨y, hy⟩ : ∃ y, y = stQ s Q h z ζ := ⟨_, rfl⟩
  rw [← hy]
  have k : ∀ b, dir (h • stdOrthonormalBasis ℝ E b, stdOrthonormalBasis ℝ E b) f y = h * dir (bs (.inl b)) f y + dir (bs (.inr b)) f y := fun b => by
    have : (h • stdOrthonormalBasis ℝ E b, stdOrthonormalBasis ℝ E b) = h • bs (.inl b) + bs (.inr b) := by simp [bs]
    rw [dir, this, map_add, map_smul]; rfl
  simp only [k, Fintype.sum_sum_type, Sk]
  rcases κ with a | a
  · have z1 : ∀ b, (Sum.inl a : Cd E) ≠ .inr b := fun b => Sum.inl_ne_inr
    simp only [z1, if_false, bs, inner_zero_right, zero_add]
    rw [← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun b _ => by ring)
  · have z1 : ∀ b, ((Sum.inr a : Cd E) = .inr b) = (b = a) := fun b => propext ⟨fun h => (Sum.inr_injective h).symm, fun h => by rw [h]⟩
    have z2 : ∀ b, ⟪stdOrthonormalBasis ℝ E b, (bs (.inr a : Cd E)).2⟫ = if b = a then (1 : ℝ) else 0 := fun b =>
      (stdOrthonormalBasis ℝ E).inner_eq_ite b a
    have z3 : dir ((bs (.inr a : Cd E)).1, (0 : E)) f y = 0 := by
      rw [dir, show ((bs (.inr a : Cd E)).1, (0 : E)) = 0 from rfl, map_zero]
    simp only [z1, z2, z3, zero_add]
    have z4 : dir (bs (.inr a)) f y = ∑ b, (if b = a then (1 : ℝ) else 0) * dir (bs (.inr b)) f y := by
      simp
    rw [z4, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring

/-- The directions of the derivatives after one step: the positions, and the directions in which the noise acts. -/
noncomputable def nb (h : ℝ) : Cd E → E × E
  | .inl a => bs (.inl a)
  | .inr a => (h • stdOrthonormalBasis ℝ E a, stdOrthonormalBasis ℝ E a)

/-- The small coefficients of the derivative of one step in the directions `nb`. No derivative in a position occurs. -/
noncomputable def Sn (s : E → E) (Q : E → F →L[ℝ] E) (κ : Cd E) : Cd E → ℝ → E × E → F → ℝ
  | .inl _ => fun _ _ _ => 0
  | .inr b => wS s Q (bs κ) b

theorem Sn_sm (D : Data U s Q R S α ζ₀) (κ κ' : Cd E) : Sm (Sn s Q κ κ') := by
  rcases κ' with b | b
  · exact Sm.zero
  · exact wS_sm D (bs κ) b

/-- **The chain rule in the directions of the noise.** -/
theorem chain_nb (D : Data U s Q R S α ζ₀) {f : E × E → ℝ} (hf : Differentiable ℝ f) (h : ℝ) (ζ : F) (z : E × E) (κ : Cd E) :
    fderiv ℝ (fun z => f (stQ s Q h z ζ)) z (bs κ) =
      dir (nb h κ) f (stQ s Q h z ζ) + ∑ κ', Sn s Q κ κ' h z ζ * dir (nb h κ') f (stQ s Q h z ζ) := by
  rw [(chain D hf h ζ z (bs κ)).2]
  obtain ⟨y, hy⟩ : ∃ y, y = stQ s Q h z ζ := ⟨_, rfl⟩
  rw [← hy]
  simp only [Fintype.sum_sum_type, Sn, zero_mul, sum_const_zero, zero_add]
  rcases κ with a | a
  · simp only [bs, inner_zero_right, zero_add, nb]
  · have z2 : ∀ b, ⟪stdOrthonormalBasis ℝ E b, (bs (.inr a : Cd E)).2⟫ = if b = a then (1 : ℝ) else 0 := fun b =>
      (stdOrthonormalBasis ℝ E).inner_eq_ite b a
    have z3 : dir ((bs (.inr a : Cd E)).1, (0 : E)) f y = 0 := by
      rw [dir, show ((bs (.inr a : Cd E)).1, (0 : E)) = 0 from rfl, map_zero]
    simp only [z2, z3, zero_add, nb, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- The state after one step grows linearly in the state and in the noise. -/
theorem st_size (D : Data U s Q R S α ζ₀) : ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z ζ, ‖stQ s Q h z ζ‖ ^ 2 ≤ C * (1 + ‖z‖ ^ 2 + ‖ζ‖ ^ 2) := by
  obtain ⟨B, B0, hB⟩ := D.bQ.bound
  obtain ⟨G, G0, hG⟩ := (bd_fr D.bQ).bound
  obtain ⟨l, l0, hl⟩ := (bd_ds D.force).bound
  have ls : ∀ x, ‖s x‖ ≤ ‖s 0‖ + l * ‖x‖ := fun x => by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := s) (C := l)
      (fun y _ => (D.force.smooth.differentiable (by simp)) y) (fun y _ => hl y) (Set.mem_univ 0) (Set.mem_univ x)
    rw [sub_zero] at this
    linarith [norm_sub_norm_le (s x) (s 0)]
  obtain ⟨A, hA⟩ : ∃ A, A = 2 + ‖s 0‖ + l + G + 2 * B := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨3 * (1 + A) ^ 2, by positivity, fun h h0 h1 z ζ => ?_⟩
  have z1 := norm_fst_le z
  have z2 := norm_snd_le z
  have n0 := norm_nonneg z
  have m0 := norm_nonneg ζ
  have nv : ‖vlQ s Q h z ζ‖ ≤ A * (1 + ‖z‖ + ‖ζ‖) := by
    have a1 : ‖h • (s z.1 - fr Q z.1 z.2)‖ ≤ ‖s 0‖ + l * ‖z‖ + G * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      have b1 : ‖s z.1 - fr Q z.1 z.2‖ ≤ ‖s 0‖ + l * ‖z‖ + G * ‖z‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((ls _).trans (by gcongr)) ?_)
        exact ((fr Q z.1).le_opNorm z.2).trans (by gcongr; exact hG _)
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans b1
    have a2 : ‖√(2 * h) • Q z.1 ζ‖ ≤ 2 * (B * ‖ζ‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
      have b1 : √(2 * h) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith
      gcongr
      exact ((Q z.1).le_opNorm ζ).trans (by gcongr; exact hB _)
    have a3 := norm_add₃_le (a := z.2) (b := h • (s z.1 - fr Q z.1 z.2)) (c := √(2 * h) • Q z.1 ζ)
    have p1 : 0 ≤ (‖s 0‖ + l + G) * ‖ζ‖ + (1 + ‖s 0‖ + 2 * B) * ‖z‖ + (2 + l + G + 2 * B) + ‖ζ‖ * 2 := by positivity
    rw [vlQ, hA]
    linarith
  have nx : ‖z.1 + h • vlQ s Q h z ζ‖ ≤ (1 + A) * (1 + ‖z‖ + ‖ζ‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    have := (mul_le_of_le_one_left (norm_nonneg _) h1).trans nv
    linarith
  have ns : ‖stQ s Q h z ζ‖ ≤ (1 + A) * (1 + ‖z‖ + ‖ζ‖) := by
    rw [stQ, Prod.norm_def]
    refine max_le nx (nv.trans ?_)
    gcongr; linarith
  calc _ ≤ ((1 + A) * (1 + ‖z‖ + ‖ζ‖)) ^ 2 := by gcongr
    _ = (1 + A) ^ 2 * (1 + ‖z‖ + ‖ζ‖) ^ 2 := by ring
    _ ≤ (1 + A) ^ 2 * (3 * (1 + ‖z‖ ^ 2 + ‖ζ‖ ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖ζ‖ - 1), sq_nonneg (‖z‖ - ‖ζ‖)]
    _ = _ := by ring

/-- One step is continuous in the noise. -/
theorem st_cont (s : E → E) (Q : E → F →L[ℝ] E) (h : ℝ) (z : E × E) : Continuous (stQ s Q h z) := by
  unfold stQ vlQ; fun_prop

variable [MeasurableSpace F] [BorelSpace F] {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}

/-- **A slow function after one step** grows slowly in the state and in the noise. -/
theorem lg_comp (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {f : E × E → ℝ} (cf : Continuous f) (hf : Slow V f) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) : Lg fun z ζ => f (stQ s Q h z ζ) := by
  obtain ⟨C, C0, hC⟩ := st_size D
  have c0 := H.c0
  refine ⟨fun z => cf.comp (st_cont s Q h z), fun ε hε => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ε / (c * C + 1) := ⟨_, rfl⟩
  have t0 : 0 < θ := by rw [hθ]; positivity
  have t1 : θ * (c * C + 1) = ε := by rw [hθ]; field_simp
  obtain ⟨A, A0, hA⟩ := hf θ t0
  refine ⟨A * exp (θ * (c * (1 + C))), by positivity, fun z ζ => (hA _).trans ?_⟩
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A0
  have a1 := H.high (stQ s Q h z ζ)
  have a2 := mul_le_mul_of_nonneg_left (hC h h0 h1 z ζ) c0.le
  have a3 := mul_le_mul_of_nonneg_left (a1.trans (by linarith : _ ≤ c + c * (C * (1 + ‖z‖ ^ 2 + ‖ζ‖ ^ 2)))) t0.le
  have a4 : 0 ≤ θ * (‖z‖ ^ 2 + ‖ζ‖ ^ 2) := by positivity
  rw [← t1]
  linarith

/-- Growth below every Gaussian is slow growth. -/
theorem slow_of (H : Energy s Q V κ K c θ₀ h₀) {g : E × E → ℝ} (hg : ∀ ε : ℝ, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ z, |g z| ≤ C * exp (ε * ‖z‖ ^ 2)) :
    Slow V g := fun θ hθ => by
  have c0 := H.c0
  obtain ⟨C, C0, hC⟩ := hg (θ / c) (by positivity)
  refine ⟨C * exp θ, by positivity, fun z => (hC z).trans ?_⟩
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) C0
  have a := mul_le_mul_of_nonneg_left (H.low z) (by positivity : 0 ≤ θ / c)
  have e : θ / c * (c * (1 + V z)) = θ + θ * V z := by field_simp
  linarith

end RTS.FricChain
