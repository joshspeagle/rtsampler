import RTS.Dynamics.Flow.FlowFrequency
import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.PolarGaussian.SphereMoments
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The collective frequency of a target (paper: `thm:omega-L`)

`L ∈ C³` with normalised density `e^{-L}`, and the flow `x' = u`, `u' = c P_u s(x)` with `s = -∇L` and
`c = 1/(D-1)`. The derivatives of `L` along the flow are the derivatives at zero of `t ↦ L(x_t)`. If
those of order at most three are square integrable, the expansion, the spectral measure with its
moments, and the comparison with the cosine hold.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.FlowOmega

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowFrequency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The iterated derivative of a function on `E × E` along the vector field of the flow. -/
noncomputable def lieN (F : E → E) (g : E × E → ℝ) : ℕ → E × E → ℝ
  | 0 => g
  | k + 1 => fun z => fderiv ℝ (lieN F g k) z (field F z)

theorem contDiff_field {F : E → E} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 2 (field F) := by
  have a : ContDiff ℝ 2 fun z : E × E => F z.1 := hF.comp contDiff_fst
  exact contDiff_snd.prodMk (a.sub ((contDiff_snd.inner ℝ a).smul contDiff_snd))

theorem contDiff_lieN {F : E → E} (hF : ContDiff ℝ 2 F) {g : E × E → ℝ} (hg : ContDiff ℝ 3 g) :
    ∀ k ≤ 3, ContDiff ℝ ((3 - k : ℕ) : WithTop ℕ∞) (lieN F g k)
  | 0, _ => by
    change ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) g
    exact_mod_cast hg
  | k + 1, hk => by
    have ih := contDiff_lieN hF hg k (by omega)
    have h1 : ((3 - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((3 - k : ℕ) : WithTop ℕ∞) := by
      have : 3 - (k + 1) + 1 = 3 - k := by omega
      rw [← this]; push_cast; exact le_rfl
    have h2 : ((3 - (k + 1) : ℕ) : WithTop ℕ∞) ≤ 2 := by
      have : 3 - (k + 1) ≤ 2 := by omega
      exact_mod_cast this
    exact (ih.fderiv_right h1).clm_apply ((contDiff_field hF).of_le h2)

variable [FiniteDimensional ℝ E]

/-- The `k`-th derivative at zero of `t ↦ f(x_t)` along the flow of `F`. -/
noncomputable def dot (F : E → E) (f : E → ℝ) (k : ℕ) (z : Phase E) : ℝ :=
  iteratedDeriv k (fun t => f (flow F t z).1) 0

theorem lie_deriv {F : E → E} (hF : ContDiff ℝ 2 F) {g : E × E → ℝ} (hg : ContDiff ℝ 3 g) {k : ℕ}
    (hk : k < 3) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => lieN F g k (emb (flow F t z))) (lieN F g (k + 1) (emb (flow F t z))) t := by
  have hl : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  have d : Differentiable ℝ (lieN F g k) := (contDiff_lieN hF hg k hk.le).differentiable (by
    have : 3 - k ≠ 0 := by omega
    exact_mod_cast this)
  exact (d (emb (flow F t z))).hasFDerivAt.comp_hasDerivAt t ((isRay_flow hl z).emb t)

theorem iter_eq {F : E → E} (hF : ContDiff ℝ 2 F) {L : E → ℝ} (hL : ContDiff ℝ 3 L) (z : Phase E) :
    ∀ k ≤ 3, iteratedDeriv k (fun t => L (flow F t z).1) =
      fun t => lieN F (fun p => L p.1) k (emb (flow F t z))
  | 0, _ => by simp only [iteratedDeriv_zero]; rfl
  | k + 1, hk => by
    rw [iteratedDeriv_succ, iter_eq hF hL z k (by omega)]
    exact funext fun t => (lie_deriv hF (hL.comp contDiff_fst) (by omega) z t).deriv

theorem dot_eq {F : E → E} (hF : ContDiff ℝ 2 F) {L : E → ℝ} (hL : ContDiff ℝ 3 L) {k : ℕ}
    (hk : k ≤ 3) (z : Phase E) : dot F L k z = lieN F (fun p => L p.1) k (emb z) := by
  have hl : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  rw [dot, iter_eq hF hL z k hk]
  simp only [flow_zero hl]

variable [MeasurableSpace E] [BorelSpace E]

/-- The field `c s` with `s = -∇L` and `c = 1/(D-1)`. -/
noncomputable def fld (L : E → ℝ) (x : E) : E := (cod E : ℝ)⁻¹ • -(gradient L x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_gradient {L : E → ℝ} (hL : ContDiff ℝ 3 L) : ContDiff ℝ 2 fun x => gradient L x := by
  have := hL.fderiv_right (m := 2) (by norm_num)
  exact (toDual ℝ E).symm.contDiff.comp this

omit [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_fld {L : E → ℝ} (hL : ContDiff ℝ 3 L) : ContDiff ℝ 2 (fld L) :=
  contDiff_const.smul (contDiff_gradient hL).neg

/-- The mean-zero potential. -/
noncomputable def ctr (L : E → ℝ) (z : Phase E) : ℝ := L z.1 - ∫ w : Phase E, L w.1 ∂rho L

/-- The autocorrelation of `L` at arc `S` under the flow. -/
noncomputable def corr (L : E → ℝ) (S : ℝ) : ℝ :=
  cov[fun z : Phase E => L z.1, fun z => L (flow (fld L) S z).1; rho L] /
    Var[fun z : Phase E => L z.1; rho L]

/-- `Ω_L² = E L̇² / Var L`. -/
noncomputable def om2 (L : E → ℝ) : ℝ :=
  (∫ z, dot (fld L) L 1 z ^ 2 ∂rho L) / Var[fun z : Phase E => L z.1; rho L]

/-- `Ω_{F,L}⁴ = E L̈² / Var L`. -/
noncomputable def om4 (L : E → ℝ) : ℝ :=
  (∫ z, dot (fld L) L 2 z ^ 2 ∂rho L) / Var[fun z : Phase E => L z.1; rho L]

variable {L : E → ℝ}

theorem flow_Flow (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) :
    Flow (fun t z => flow (fld L) t z) (rho L) := by
  have hl : LocallyLipschitz (fld L) := ((contDiff_fld hL).of_le (by norm_num)).locallyLipschitz
  exact ⟨flow_zero hl, flow_add hl, flow_target (Score.of_contDiff (hL.of_le (by norm_num))) hD,
    measurable_flow hl⟩

variable [IsProbabilityMeasure (rho L)]

theorem steps (hL : ContDiff ℝ 3 L) (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L)) :
    Step (fun t z => flow (fld L) t z) (rho L) (ctr L) (dot (fld L) L 1) ∧
      Step (fun t z => flow (fld L) t z) (rho L) (dot (fld L) L 1) (dot (fld L) L 2) ∧
      Step (fun t z => flow (fld L) t z) (rho L) (dot (fld L) L 2) (dot (fld L) L 3) := by
  have hF := contDiff_fld hL
  have hl : LocallyLipschitz (fld L) := (hF.of_le (by norm_num)).locallyLipschitz
  have hg : ContDiff ℝ 3 fun p : E × E => L p.1 := hL.comp contDiff_fst
  have d : ∀ k < 3, ∀ z t, HasDerivAt (fun t => dot (fld L) L k (flow (fld L) t z))
      (dot (fld L) L (k + 1) (flow (fld L) t z)) t := fun k hk z t => by
    rw [dot_eq hF hL (by omega)]
    simp_rw [fun w => dot_eq hF hL hk.le w]
    exact lie_deriv hF hg hk z t
  have c : ∀ k ≤ 3, ∀ z, Continuous fun t => dot (fld L) L k (flow (fld L) t z) := fun k hk z => by
    simp_rw [fun w => dot_eq hF hL hk w]
    refine (contDiff_lieN hF hg k hk).continuous.comp ?_
    exact isometry_emb.continuous.comp (isRay_flow hl z).continuous
  have e0 : ∀ z, dot (fld L) L 0 z = L z.1 := fun z => by
    rw [dot_eq hF hL (by norm_num)]; rfl
  refine ⟨⟨fun z t => ?_, c 1 (by norm_num), ?_, hm 1 (by norm_num)⟩,
    ⟨d 1 (by norm_num), c 2 (by norm_num), hm 1 (by norm_num), hm 2 (by norm_num)⟩,
    ⟨d 2 (by norm_num), c 3 le_rfl, hm 2 (by norm_num), hm 3 le_rfl⟩⟩
  · have := (d 0 (by norm_num) z t).sub_const (∫ w : Phase E, L w.1 ∂rho L)
    simp only [e0] at this
    exact this
  · have := (hm 0 (by norm_num)).sub (memLp_const (∫ w : Phase E, L w.1 ∂rho L))
    rw [funext e0] at this
    exact this

omit [IsProbabilityMeasure (rho L)] in
theorem measurable_pot (hL : ContDiff ℝ 3 L) : Measurable fun z : Phase E => L z.1 :=
  hL.continuous.measurable.comp measurable_fst

omit [IsProbabilityMeasure (rho L)] in
theorem var_eq (hL : ContDiff ℝ 3 L) :
    Var[fun z : Phase E => L z.1; rho L] = ∫ z, ctr L z ^ 2 ∂rho L := by
  rw [variance_eq_integral (measurable_pot hL).aemeasurable]; rfl

theorem corr_eq (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) :
    corr L S = cor (fun t z => flow (fld L) t z) (rho L) (ctr L) (ctr L) S /
      ∫ z, ctr L z ^ 2 ∂rho L := by
  have mp := (flow_Flow hL hD).mp S
  have e : ∫ z, L (flow (fld L) S z).1 ∂rho L = ∫ z : Phase E, L z.1 ∂rho L := by
    conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.aemeasurable (measurable_pot hL).aestronglyMeasurable]
  rw [corr, var_eq hL, covariance, e]; rfl

/-- `thm:omega-L`(i): the expansion with its remainder. -/
theorem omega_i (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L)) (hV : 0 < Var[fun z : Phase E => L z.1; rho L])
    (S : ℝ) :
    |corr L S - (1 - om2 L * S ^ 2 / 2 + om4 L * S ^ 4 / 24)| ≤
      S ^ 6 * (∫ z, dot (fld L) L 3 z ^ 2 ∂rho L) /
        (720 * Var[fun z : Phase E => L z.1; rho L]) := by
  obtain ⟨h0, h1, h2⟩ := steps hL hm
  have := expansion (flow_Flow hL hD) h0 h1 h2 S
  rw [corr_eq hL hD, om2, om4]
  rw [var_eq hL] at hV ⊢
  have e : cor (fun t z => flow (fld L) t z) (rho L) (ctr L) (ctr L) S / (∫ z, ctr L z ^ 2 ∂rho L) -
      (1 - (∫ z, dot (fld L) L 1 z ^ 2 ∂rho L) / (∫ z, ctr L z ^ 2 ∂rho L) * S ^ 2 / 2 +
        (∫ z, dot (fld L) L 2 z ^ 2 ∂rho L) / (∫ z, ctr L z ^ 2 ∂rho L) * S ^ 4 / 24) =
      (cor (fun t z => flow (fld L) t z) (rho L) (ctr L) (ctr L) S -
        ((∫ z, ctr L z ^ 2 ∂rho L) - (∫ z, dot (fld L) L 1 z ^ 2 ∂rho L) * S ^ 2 / 2 +
          (∫ z, dot (fld L) L 2 z ^ 2 ∂rho L) * S ^ 4 / 24)) / ∫ z, ctr L z ^ 2 ∂rho L := by
    field_simp
  rw [e, abs_div, abs_of_pos hV, div_le_iff₀ hV]
  refine this.trans_eq ?_
  field_simp

/-- `thm:omega-L`(ii): there is exactly one symmetric probability measure `ν` with
`C_L(S) = ∫ cos(ω S) dν` for all `S`. Every probability measure with this representation has second and
fourth moments `Ω_L²` and `Ω_{F,L}⁴`, and the anharmonicity ratio is the squared coefficient of
variation of `ω²`. -/
theorem omega_ii (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L)) (hV : 0 < Var[fun z : Phase E => L z.1; rho L])
    (hΩ : 0 < om2 L) :
    (∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.map (fun ω => -ω) = ν ∧
        ∀ S, ∫ ω, cos (ω * S) ∂ν = corr L S) ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ S, ∫ ω, cos (ω * S) ∂ν = corr L S) →
        Integrable (fun ω : ℝ => ω ^ 4) ν ∧ ∫ ω, ω ^ 2 ∂ν = om2 L ∧ ∫ ω, ω ^ 4 ∂ν = om4 L ∧
        Var[fun ω => ω ^ 2; ν] / (∫ ω, ω ^ 2 ∂ν) ^ 2 = om4 L / om2 L ^ 2 - 1 := by
  obtain ⟨h0, h1, h2⟩ := steps hL hm
  have hV' := hV
  rw [var_eq hL] at hV'
  obtain ⟨U, H⟩ := spectral_measure (flow_Flow hL hD) h0 h1 h2 hV'
  simp_rw [← corr_eq hL hD] at U H
  refine ⟨U, fun ν p h => ?_⟩
  obtain ⟨i4, m2, m4⟩ := H ν p h
  have m2' : ∫ ω, ω ^ 2 ∂ν = om2 L := by rw [m2, om2, var_eq hL]
  have m4' : ∫ ω, ω ^ 4 ∂ν = om4 L := by rw [m4, om4, var_eq hL]
  have sq : √(om2 L) ^ 2 = om2 L := sq_sqrt hΩ.le
  have an := (Frequency.anharmonicity i4 (sqrt_pos.mpr hΩ) (by rw [m2', sq])).2
  refine ⟨i4, m2', m4', ?_⟩
  rw [an, m4', show √(om2 L) ^ 4 = (√(om2 L) ^ 2) ^ 2 by ring, sq]

/-- `thm:omega-L`(iii): the comparison with the cosine and the first return. -/
theorem omega_iii (hL : ContDiff ℝ 3 L) (hD : 2 ≤ Module.finrank ℝ E)
    (hm : ∀ k ≤ 3, MemLp (dot (fld L) L k) 2 (rho L)) (hV : 0 < Var[fun z : Phase E => L z.1; rho L])
    {Ω : ℝ} (hΩ : 0 < Ω) (e : Ω ^ 2 = om2 L) :
    (∀ S, |corr L S - cos (Ω * S)| ≤ Ω * |S| * √(om4 L / Ω ^ 4 - 1)) ∧
      1 - corr L (2 * π / Ω) ≤ 2 * π ^ 2 * (om4 L / Ω ^ 4 - 1) := by
  obtain ⟨h0, h1, h2⟩ := steps hL hm
  have hV' := hV
  rw [var_eq hL] at hV'
  have := harmonic_bounds (κ := om4 L / Ω ^ 4) (flow_Flow hL hD) h0 h1 h2 hV' hΩ
    (by rw [e, om2, var_eq hL]) (by rw [om4, var_eq hL])
  simpa only [corr_eq hL hD] using this

end RTS.FlowOmega
