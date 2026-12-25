import RTS.Bias.Shadow.PalindromicBrackets

/-!
# The splitting lemma on a manifold (paper: `lem:splitting`)

A smooth vector field on a manifold `M` is a derivation of the algebra of smooth functions, and the bracket is the commutator.
`splitting` shows for a palindromic composition `Φ_h` of the flows of `X` and `Y` with arcs of sum `1` that
`(f(Φ_h z) - f(φ_h z)) / h³` tends to `(α₂ [X, [X, Y]] + β₂ [Y, [Y, X]]) f(z)` for every smooth `f`, where `φ` is the flow of
`X + Y`. This is the `h²` term of the modified field. `div_X2` is its weighted divergence. The divergence is defined by
integration by parts (`IsDiv`), it is unique (`isDiv_unique`), and its rule for brackets is proved (`isDiv_lie`).
-/

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
open RTS.ShadowWord RTS.BracketSplit RTS.Sampler

namespace RTS.BracketSplitManifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth functions on `M`. -/
abbrev Fn := C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯

/-- The smooth vector fields on `M`, as derivations of the smooth functions. -/
abbrev Fld := Derivation ℝ (Fn I M) (Fn I M)

variable {I M}

/-! ### The local error of a palindromic composition -/

/-- `φ` is the flow of `X` for all times. -/
structure IsFlow (X : Fld I M) (φ : ℝ → M → M) : Prop where
  cont : Continuous fun p : ℝ × M => φ p.1 p.2
  zero : ∀ z, φ 0 z = z
  deriv : ∀ (f : Fn I M) z t, HasDerivAt (fun t => f (φ t z)) (X f (φ t z)) t

/-- Iterated derivatives of `f`. The head of the word is the derivative that is taken last. -/
def it (X Y : Fld I M) (f : Fn I M) : List Bool → Fn I M
  | [] => f
  | true :: w => X (it X Y f w)
  | false :: w => Y (it X Y f w)

variable {X Y : Fld I M} {A B φ : ℝ → M → M}

theorem tower (hA : IsFlow X A) (hB : IsFlow Y B) (f : Fn I M) : Tower A B fun w => it X Y f w where
  contA := hA.cont
  contB := hB.cont
  A0 := hA.zero
  B0 := hB.zero
  cont w _ := (it X Y f w).contMDiff.continuous
  dA w _ z t := hA.deriv (it X Y f w) z t
  dB w _ z t := hB.deriv (it X Y f w) z t

theorem sumFlow (hφ : IsFlow (X + Y) φ) (f : Fn I M) : SumFlow φ fun w => it X Y f w where
  cont := hφ.cont
  zero := hφ.zero
  deriv w _ z t := hφ.deriv (it X Y f w) z t

/-- `lem:splitting`, the coefficients: for a palindromic composition of the flows of `X` and `Y` whose arcs have the sums `1`,
the local error relative to the flow of `X + Y` is `h³ X₂ f + o(h³)` with `X₂ = α₂ [X, [X, Y]] + β₂ [Y, [Y, X]]`. -/
theorem splitting (hA : IsFlow X A) (hB : IsFlow Y B) (hφ : IsFlow (X + Y) φ) {l : List Sub} (hl : l.reverse = l)
    (hp : (path l).p = 1) (hr : (path l).r = 1) (f : Fn I M) (z : M) :
    Tendsto (fun h : ℝ => (f (go A B h l z) - f (φ h z)) / h ^ 3) (𝓝[≠] 0)
      (𝓝 ((alpha l • ⁅X, ⁅X, Y⁆⁆ + beta l • ⁅Y, ⁅Y, X⁆⁆ : Fld I M) f z)) := by
  obtain ⟨ε, t, e⟩ := local_error (tower hA hB f) (sumFlow hφ f) hl hp hr z
  have h1 : (alpha l • ⁅X, ⁅X, Y⁆⁆ + beta l • ⁅Y, ⁅Y, X⁆⁆ : Fld I M) f z =
      alpha l * brA (fun w => it X Y f w) z + beta l * brB (fun w => it X Y f w) z + 0 := by
    simp only [Derivation.add_apply, Derivation.smul_apply, Derivation.commutator_apply, map_sub, brA, brB, it]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring
  rw [h1]
  refine ((tendsto_const_nhds.add t).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h0 : h ^ 3 ≠ 0 := pow_ne_zero 3 hh
  rw [eq_div_iff h0]
  exact (mul_comm _ _).trans (e h).symm

/-- `lem:splitting`, the coefficients of `e^{hX/2} e^{hY} e^{hX/2}`. -/
theorem splitting_XYX (hA : IsFlow X A) (hB : IsFlow Y B) (hφ : IsFlow (X + Y) φ) (f : Fn I M) (z : M) :
    Tendsto (fun h : ℝ => (f (A (h / 2) (B h (A (h / 2) z))) - f (φ h z)) / h ^ 3) (𝓝[≠] 0)
      (𝓝 ((-(1 / 24 : ℝ) • ⁅X, ⁅X, Y⁆⁆ + (1 / 12 : ℝ) • ⁅Y, ⁅Y, X⁆⁆ : Fld I M) f z)) := by
  have := splitting hA hB hφ (l := DKD 1) rfl (by rw [path_DKD]) (by rw [path_DKD]) f z
  rw [const_DKD.1, const_DKD.2] at this
  refine this.congr fun h => ?_
  simp only [DKD, go, mul_one, mul_one_div]

/-- `lem:splitting`, the coefficients of `e^{hY/2} e^{hX} e^{hY/2}`. -/
theorem splitting_YXY (hA : IsFlow X A) (hB : IsFlow Y B) (hφ : IsFlow (X + Y) φ) (f : Fn I M) (z : M) :
    Tendsto (fun h : ℝ => (f (B (h / 2) (A h (B (h / 2) z))) - f (φ h z)) / h ^ 3) (𝓝[≠] 0)
      (𝓝 (((1 / 12 : ℝ) • ⁅X, ⁅X, Y⁆⁆ + -(1 / 24 : ℝ) • ⁅Y, ⁅Y, X⁆⁆ : Fld I M) f z)) := by
  have := splitting hA hB hφ (l := KDK 1) rfl (by rw [path_KDK]) (by rw [path_KDK]) f z
  rw [const_KDK.1, const_KDK.2] at this
  refine this.congr fun h => ?_
  simp only [KDK, go, mul_one, mul_one_div]

/-! ### The weighted divergence -/

section divergence
variable [FiniteDimensional ℝ V] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A vector field does not enlarge the support of a function. -/
theorem tsupport_sub (X : Fld I M) (f : Fn I M) : tsupport (X f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
  by_contra hn
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := (⊤ : ℕ∞)) (isClosed_tsupport f) isClosed_singleton
    (Set.disjoint_singleton_right.mpr hn)
  have e : (χ * f : Fn I M) = 0 := by
    ext y
    by_cases hy : y ∈ tsupport f
    · have : χ y = 0 := h0 hy
      change χ y * f y = 0
      rw [this, zero_mul]
    · have : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      change χ y * f y = 0
      rw [this, mul_zero]
  have h2 : X (χ * f) z = 0 := by rw [e, map_zero]; rfl
  have h3 : χ z = 1 := h1 rfl
  have h4 : f z = 0 := image_eq_zero_of_notMem_tsupport hn
  rw [Derivation.leibniz] at h2
  have h5 : χ z * X f z + f z * X χ z = 0 := h2
  rw [h3, h4] at h5
  exact hz (by linarith)

theorem compact_deriv (X : Fld I M) {f : Fn I M} (hf : HasCompactSupport f) : HasCompactSupport (X f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_sub X f)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- `d` is the divergence of `X` with the weight `μ`: `∫ X f dμ = -∫ f d dμ` for every smooth `f` with compact support. -/
def IsDiv (μ : Measure M) (X : Fld I M) (d : Fn I M) : Prop :=
  ∀ f : Fn I M, HasCompactSupport f → ∫ z, X f z ∂μ = -∫ z, f z * d z ∂μ

variable [IsLocallyFiniteMeasure μ]

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem int_cpt {f : Fn I M} (hf : HasCompactSupport f) : Integrable f μ :=
  f.contMDiff.continuous.integrable_of_hasCompactSupport hf

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem int_mul {f : Fn I M} (hf : HasCompactSupport f) (g : Fn I M) : Integrable (fun z => f z * g z) μ :=
  int_cpt (f := f * g) (hf.mul_right (f' := g))

/-- The divergence is unique when `μ` charges every open set. -/
theorem isDiv_unique [μ.IsOpenPosMeasure] {d d' : Fn I M} (h : IsDiv μ X d) (h' : IsDiv μ X d') : d = d' := by
  have h1 : ∀ᵐ z ∂μ, d z - d' z = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((d.contMDiff.continuous.sub d'.contMDiff.continuous).locallyIntegrable) fun g hg cg => ?_
    have a := h ⟨g, hg⟩ cg
    have b := h' ⟨g, hg⟩ cg
    have i1 := int_mul (μ := μ) (f := ⟨g, hg⟩) cg d
    have i2 := int_mul (μ := μ) (f := ⟨g, hg⟩) cg d'
    have e : ∀ z, g z • (d z - d' z) =
        (show Fn I M from ⟨g, hg⟩) z * d z - (show Fn I M from ⟨g, hg⟩) z * d' z := fun z => mul_sub _ _ _
    simp only [e]
    rw [integral_sub i1 i2]
    linarith
  have h2 : (fun z => d z) = fun z => d' z :=
    (d.contMDiff.continuous.ae_eq_iff_eq μ d'.contMDiff.continuous).mp (h1.mono fun z hz => sub_eq_zero.mp hz)
  ext z
  exact congrFun h2 z

/-- `div [X, Y] = X div Y - Y div X`. -/
theorem isDiv_lie {d e : Fn I M} (hX : IsDiv μ X d) (hY : IsDiv μ Y e) : IsDiv μ ⁅X, Y⁆ (X e - Y d) := by
  intro f hf
  have cX := compact_deriv X hf
  have cY := compact_deriv Y hf
  have a1 := hX (Y f) cY
  have a2 := hY (X f) cX
  have b1 := hY (f * d) (hf.mul_right (f' := d))
  have b2 := hX (f * e) (hf.mul_right (f' := e))
  have e1 : ∀ z, Y (f * d) z = f z * Y d z + Y f z * d z := fun z => by
    rw [Derivation.leibniz]
    change f z * Y d z + d z * Y f z = _
    ring
  have e2 : ∀ z, X (f * e) z = f z * X e z + X f z * e z := fun z => by
    rw [Derivation.leibniz]
    change f z * X e z + e z * X f z = _
    ring
  simp only [e1] at b1
  simp only [e2] at b2
  rw [integral_add (int_mul hf _) (int_mul cY _)] at b1
  rw [integral_add (int_mul hf _) (int_mul cX _)] at b2
  have e3 : ∀ z, (⁅X, Y⁆ : Fld I M) f z = X (Y f) z - Y (X f) z := fun z => by rw [Derivation.commutator_apply]; rfl
  have e4 : ∀ z, f z * (X e - Y d : Fn I M) z = f z * X e z - f z * Y d z := fun z => mul_sub _ _ _
  simp only [e3, e4]
  rw [integral_sub (int_cpt (compact_deriv X cY)) (int_cpt (compact_deriv Y cX)),
    integral_sub (int_mul hf _) (int_mul hf _), a1, a2]
  have e5 : ∫ z, (f * d : Fn I M) z * e z ∂μ = ∫ z, (f * e : Fn I M) z * d z ∂μ :=
    integral_congr_ae (.of_forall fun z => by change f z * d z * e z = f z * e z * d z; ring)
  linarith

theorem isDiv_add {d e : Fn I M} (hX : IsDiv μ X d) (hY : IsDiv μ Y e) : IsDiv μ (X + Y) (d + e) := by
  intro f hf
  have e1 : ∀ z, (X + Y : Fld I M) f z = X f z + Y f z := fun z => rfl
  have e2 : ∀ z, f z * (d + e : Fn I M) z = f z * d z + f z * e z := fun z => mul_add _ _ _
  simp only [e1, e2]
  rw [integral_add (int_cpt (compact_deriv X hf)) (int_cpt (compact_deriv Y hf)),
    integral_add (int_mul hf _) (int_mul hf _), hX f hf, hY f hf]
  ring

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [IsLocallyFiniteMeasure μ] [BorelSpace M] in
theorem isDiv_smul {d : Fn I M} (hX : IsDiv μ X d) (a : ℝ) : IsDiv μ (a • X) (a • d) := by
  intro f hf
  have e1 : ∀ z, (a • X : Fld I M) f z = a * X f z := fun z => rfl
  have e2 : ∀ z, f z * (a • d : Fn I M) z = a * (f z * d z) := fun z => by
    change f z * (a * d z) = _; ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul, hX f hf]
  ring

/-- `lem:splitting`, the divergence: if `div (X + Y) = 0` and `𝔮 = div X`, then `X₂ = α [X, [X, Y]] + β [Y, [Y, X]]` has the
divergence `(X + Y)(-α X𝔮 + β Y𝔮) - 2 (α + β) [X, Y] 𝔮`. -/
theorem div_X2 {q : Fn I M} (hX : IsDiv μ X q) (hXY : IsDiv μ (X + Y) 0) (α β : ℝ) :
    IsDiv μ (α • ⁅X, ⁅X, Y⁆⁆ + β • ⁅Y, ⁅Y, X⁆⁆)
      ((X + Y) (-α • X q + β • Y q) - (2 * (α + β)) • (⁅X, Y⁆ : Fld I M) q) := by
  have hY : IsDiv μ Y (-q) := by
    have := isDiv_add hXY (isDiv_smul hX (-1))
    rwa [show X + Y + (-1 : ℝ) • X = Y by module, show (0 : Fn I M) + (-1 : ℝ) • q = -q by module] at this
  have h1 := isDiv_lie hX hY
  have h2 := isDiv_lie hY hX
  have h3 := isDiv_add (isDiv_smul (isDiv_lie hX h1) α) (isDiv_smul (isDiv_lie hY h2) β)
  convert h3 using 1
  simp only [Derivation.add_apply, Derivation.commutator_apply, map_add, map_sub, map_neg, Derivation.map_smul]
  module

/-- `lem:splitting` for `e^{hX/2} e^{hY} e^{hX/2}`. -/
theorem div_XYX {q : Fn I M} (hX : IsDiv μ X q) (hXY : IsDiv μ (X + Y) 0) :
    IsDiv μ (-(1 / 24 : ℝ) • ⁅X, ⁅X, Y⁆⁆ + (1 / 12 : ℝ) • ⁅Y, ⁅Y, X⁆⁆)
      ((X + Y) ((1 / 24 : ℝ) • X q + (1 / 12 : ℝ) • Y q) - (1 / 12 : ℝ) • (⁅X, Y⁆ : Fld I M) q) := by
  have := div_X2 hX hXY (-(1 / 24)) (1 / 12)
  rwa [neg_neg, show (2 * (-(1 / 24) + 1 / 12) : ℝ) = 1 / 12 by norm_num] at this

/-- `lem:splitting` for `e^{hY/2} e^{hX} e^{hY/2}`. -/
theorem div_YXY {q : Fn I M} (hX : IsDiv μ X q) (hXY : IsDiv μ (X + Y) 0) :
    IsDiv μ ((1 / 12 : ℝ) • ⁅X, ⁅X, Y⁆⁆ + -(1 / 24 : ℝ) • ⁅Y, ⁅Y, X⁆⁆)
      ((X + Y) (-(1 / 12 : ℝ) • X q + -(1 / 24 : ℝ) • Y q) - (1 / 12 : ℝ) • (⁅X, Y⁆ : Fld I M) q) := by
  have := div_X2 hX hXY (1 / 12) (-(1 / 24))
  rwa [show (2 * (1 / 12 + -(1 / 24)) : ℝ) = 1 / 12 by norm_num] at this

end divergence

/-! ### Linear fields satisfy the hypotheses -/

section linear
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The vector field `p ↦ T p` on a normed space. -/
noncomputable def lin (T : W →L[ℝ] W) : Fld 𝓘(ℝ, W) W :=
  Derivation.mk'
    { toFun := fun f => ⟨fun p => fderiv ℝ f p (T p), contMDiff_iff_contDiff.mpr
        (((contMDiff_iff_contDiff.mp f.contMDiff).fderiv_right (m := ∞) (by simp)).clm_apply T.contDiff)⟩
      map_add' := fun f g => by
        ext p
        have hf := ((contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) p).hasFDerivAt
        have hg := ((contMDiff_iff_contDiff.mp g.contMDiff).differentiable (by simp) p).hasFDerivAt
        have h : fderiv ℝ (fun p => f p + g p) p = _ := (hf.add hg).fderiv
        change fderiv ℝ (fun p => f p + g p) p (T p) = _
        rw [h]; rfl
      map_smul' := fun a f => by
        ext p
        have hf := ((contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) p).hasFDerivAt
        have h : fderiv ℝ (fun p => a * f p) p = _ := (hf.const_mul a).fderiv
        change fderiv ℝ (fun p => a * f p) p (T p) = _
        rw [h]; rfl }
    fun f g => by
      ext p
      have hf := ((contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) p).hasFDerivAt
      have hg := ((contMDiff_iff_contDiff.mp g.contMDiff).differentiable (by simp) p).hasFDerivAt
      have h : fderiv ℝ (fun p => f p * g p) p = _ := (hf.mul hg).fderiv
      change fderiv ℝ (fun p => f p * g p) p (T p) = _
      rw [h]; rfl

theorem lin_add (T U : W →L[ℝ] W) : lin (T + U) = lin T + lin U := by
  ext f p
  exact map_add (fderiv ℝ f p) (T p) (U p)

/-- Every linear field on a Banach space has a flow for all times, and so has the sum of two of them. The hypotheses of
`splitting` therefore hold for every pair of linear fields. -/
theorem isFlow_lin [CompleteSpace W] (T : W →L[ℝ] W) : IsFlow (lin T) fun t p => NormedSpace.exp (t • T) p where
  cont := by
    have h : Continuous fun t : ℝ => NormedSpace.exp (t • T) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const' (𝕂 := ℝ) T t).continuousAt
    exact (h.comp continuous_fst).clm_apply continuous_snd
  zero p := by simp
  deriv f p t := by
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) T t).clm_apply (hasDerivAt_const t p)
    have h2 := ((contMDiff_iff_contDiff.mp f.contMDiff).differentiable (by simp) (NormedSpace.exp (t • T) p)).hasFDerivAt
    refine (h2.comp_hasDerivAt t h1).congr_deriv ?_
    rw [map_zero, add_zero]; rfl

theorem splitting_lin [CompleteSpace W] (T U : W →L[ℝ] W) (f : Fn 𝓘(ℝ, W) W) (p : W) :
    Tendsto (fun h : ℝ => (f (NormedSpace.exp ((h / 2) • T) (NormedSpace.exp (h • U) (NormedSpace.exp ((h / 2) • T) p))) -
      f (NormedSpace.exp (h • (T + U)) p)) / h ^ 3) (𝓝[≠] 0)
      (𝓝 ((-(1 / 24 : ℝ) • ⁅lin T, ⁅lin T, lin U⁆⁆ + (1 / 12 : ℝ) • ⁅lin U, ⁅lin U, lin T⁆⁆ : Fld 𝓘(ℝ, W) W) f p)) :=
  splitting_XYX (isFlow_lin T) (isFlow_lin U) (lin_add T U ▸ isFlow_lin (T + U)) f p

end linear

end RTS.BracketSplitManifold
