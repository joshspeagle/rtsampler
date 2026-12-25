import RTS.Bias.Shadow.ShadowEnergyThirdOrder
import RTS.Dynamics.GaussianEnergy.EnergyIdentity
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Dynamics.Flow.FlowReversalGaussian

/-!
# Order `h⁴` on the Gaussian (paper: `rem:h4`), and the exact one-step defect

On `N(0, I_D)` the defect of `ρ_h = e^{-h² φ} ρ₀` under one DKD step is exactly `(D-1) Γ_r(δ, β)` with
`δ = h c |y|` at the midpoint `y` and the rapidity `β` (`dg_rapidity`). Hence `|𝔡| ≤ c⁴ |h|⁵ |y|⁵ / 45` at every
point (`dg_le`), the coefficient of `h⁵` is `𝔡₅ = (c⁴/90) q m (q² - 2m)` (`gauss_fifth`), and the
density `e^{-h² φ - h⁴ φ₄} ρ₀` with `φ₄ = (c²/360) m (2 + c m - 2 c q²)` has a defect `O(h⁷)` on compact sets
(`gauss_phi4`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open RTS.ShadowTaylor RTS.ShadowWord RTS.ShadowDensity RTS.ShadowSmooth RTS.ShadowMain RTS.Sampler RTS.FlowSteps
open RTS.KdkGeneral RTS.ShadowThm RTS.ShadowThird RTS.EnergyIdentity RTS.GaussianStart

namespace RTS.ShadowGauss

/-! ### The remainder `Γ_r` to fifth order -/

/-- `p5'` along `tanh`. -/
def p6 (y : ℝ) : ℝ := (1 - y ^ 2) * (-272 * y + 960 * y ^ 3 - 720 * y ^ 5)

theorem d5 (x : ℝ) : HasDerivAt (fun x => p5 (tanh x)) (p6 (tanh x)) x := by
  have h : ∀ y : ℝ, HasDerivAt p5 (-272 * y + 960 * y ^ 3 - 720 * y ^ 5) y := fun y => by
    have h1 := ((hasDerivAt_pow 2 y).const_sub 1).fun_mul
      ((((hasDerivAt_pow 2 y).const_mul 120).const_sub 16).fun_add ((hasDerivAt_pow 4 y).const_mul 120))
    refine h1.congr_deriv ?_
    push_cast; ring
  refine (comp_tanh (h (tanh x))).congr_deriv ?_
  simp only [p6, p1]; ring

theorem tanh_sq_le (x : ℝ) : tanh x ^ 2 ≤ 1 := by
  rw [tanh_eq_sinh_div_cosh, div_pow, div_le_one (by have := cosh_pos x; positivity), cosh_sq]
  linarith

theorem abs_p4_le (x : ℝ) : |p4 (tanh x)| ≤ 16 := by
  have h1 := tanh_sq_le x
  have h2 : |tanh x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact h1
  have h0 := sq_nonneg (tanh x)
  have e : p4 (tanh x) = (1 - tanh x ^ 2) * (16 - 24 * tanh x ^ 2) * tanh x := by simp only [p4]; ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - tanh x ^ 2)]
  have h3 : |16 - 24 * tanh x ^ 2| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : (1 - tanh x ^ 2) * |16 - 24 * tanh x ^ 2| ≤ 1 * 16 :=
    mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)
  have h5 := mul_le_mul h4 h2 (abs_nonneg _) (by norm_num)
  linarith

theorem continuous_tanh' : Continuous tanh :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh x).continuousAt

/-- `E` and its first five derivatives in `s`. -/
noncomputable def EE (i : ℕ) (s β : ℝ) : ℝ := match i with
  | 0 => E β s
  | 1 => s / 3 * (p1 (tanh (β + s)) - p1 (tanh (β - s)) - s * (p2 (tanh (β + s)) + p2 (tanh (β - s))))
  | 2 => (p1 (tanh (β + s)) - p1 (tanh (β - s)) - s * (p2 (tanh (β + s)) + p2 (tanh (β - s)))) / 3 -
      s ^ 2 / 3 * (p3 (tanh (β + s)) - p3 (tanh (β - s)))
  | 3 => -s * (p3 (tanh (β + s)) - p3 (tanh (β - s))) - s ^ 2 / 3 * (p4 (tanh (β + s)) + p4 (tanh (β - s)))
  | 4 => -(p3 (tanh (β + s)) - p3 (tanh (β - s))) - 5 / 3 * s * (p4 (tanh (β + s)) + p4 (tanh (β - s))) -
      s ^ 2 / 3 * (p5 (tanh (β + s)) - p5 (tanh (β - s)))
  | _ => -(8 / 3) * (p4 (tanh (β + s)) + p4 (tanh (β - s))) - 7 / 3 * s * (p5 (tanh (β + s)) - p5 (tanh (β - s))) -
      s ^ 2 / 3 * (p6 (tanh (β + s)) + p6 (tanh (β - s)))

theorem EE_deriv (i : ℕ) (hi : i < 5) (β s : ℝ) : HasDerivAt (fun s => EE i s β) (EE (i + 1) s β) s := by
  have hlog : ∀ x, HasDerivAt (fun x => log (cosh x)) (tanh x) x := fun x => by
    rw [tanh_eq_sinh_div_cosh]; exact (hasDerivAt_cosh x).log (cosh_pos x).ne'
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 3) (2 * s / 3) s := by simpa using (hasDerivAt_pow 2 s).div_const 3
  have hid := hasDerivAt_id' s
  have a1 := (shift d1 β s).1.fun_sub (shift d1 β s).2
  have a2 := (shift d2 β s).1.fun_add (shift d2 β s).2
  have a3 := (shift d3 β s).1.fun_sub (shift d3 β s).2
  have a4 := (shift d4 β s).1.fun_add (shift d4 β s).2
  have a5 := (shift d5 β s).1.fun_sub (shift d5 β s).2
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  · exact (((hid.fun_mul ((shift hasDerivAt_tanh β s).1.fun_add (shift hasDerivAt_tanh β s).2)).fun_sub
      ((shift hlog β s).1.fun_sub (shift hlog β s).2)).fun_sub (hsq.fun_mul a1)).congr_deriv (by simp only [EE]; ring)
  · exact ((hid.div_const 3).fun_mul (a1.fun_sub (hid.fun_mul a2))).congr_deriv (by simp only [EE]; ring)
  · exact (((a1.fun_sub (hid.fun_mul a2)).div_const 3).fun_sub (hsq.fun_mul a3)).congr_deriv (by simp only [EE]; ring)
  · exact ((hid.fun_neg.fun_mul a3).fun_sub (hsq.fun_mul a4)).congr_deriv (by simp only [EE]; ring)
  · exact ((a3.fun_neg.fun_sub ((hid.const_mul (5 / 3)).fun_mul a4)).fun_sub (hsq.fun_mul a5)).congr_deriv
      (by simp only [EE]; ring)

theorem EE_zero (β : ℝ) : EE 0 0 β = 0 ∧ EE 1 0 β = 0 ∧ EE 2 0 β = 0 ∧ EE 3 0 β = 0 ∧ EE 4 0 β = 0 ∧
    EE 5 0 β = -(16 / 3) * p4 (tanh β) := by
  refine ⟨by simp [EE, E], by simp [EE], by simp [EE], by simp [EE], by simp [EE], ?_⟩
  simp only [EE, add_zero, sub_zero]; ring

theorem EE_sum (s β : ℝ) : ∑ i ∈ Finset.range (5 + 1), EE i 0 β / i.factorial * s ^ i =
    -(2 / 45) * p4 (tanh β) * s ^ 5 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := EE_zero β
  have f5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, a0, a1, a2, a3, a4, a5, f5]
  ring

theorem EE_cont : Continuous fun p : ℝ × ℝ => EE 5 p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => tanh (p.2 + p.1) := continuous_tanh'.comp (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ => tanh (p.2 - p.1) := continuous_tanh'.comp (by fun_prop)
  have c4 : Continuous p4 := by unfold p4; fun_prop
  have c5 : Continuous p5 := by unfold p5; fun_prop
  have c6 : Continuous p6 := by unfold p6; fun_prop
  exact ((continuous_const.mul ((c4.comp h1).add (c4.comp h2))).sub
    ((continuous_const.mul continuous_fst).mul ((c5.comp h1).sub (c5.comp h2)))).sub
    (((continuous_fst.pow 2).div_const 3).mul ((c6.comp h1).add (c6.comp h2)))

/-- `Γ_r = -(δ⁵/720) tanh⁗(β) + o(δ⁵)`, with `s = δ/2`, uniformly for `β` near `β₀`. -/
theorem E_lim (β₀ : ℝ) : ∀ ε > 0, ∀ᶠ p in 𝓝 ((0 : ℝ), β₀),
    |E p.2 p.1 - -(2 / 45) * p4 (tanh p.2) * p.1 ^ 5| ≤ ε * |p.1| ^ 5 := by
  intro ε hε
  have h := taylor_family 5 EE β₀ (fun i hi z t => EE_deriv i hi z t) EE_cont.continuousAt ε hε
  refine h.mono fun p hp => ?_
  rw [EE_sum] at hp
  exact hp

/-- `|Γ_r| ≤ |δ|⁵/45` for all `δ` and all `β`. -/
theorem abs_E_le' (β s : ℝ) : |E β s| ≤ 32 / 45 * |s| ^ 5 := by
  have pos : ∀ s : ℝ, 0 ≤ s → |E β s| ≤ 32 / 45 * s ^ 5 := fun s hs => by
    have h3 : ∀ s, 0 ≤ s → |p3 (tanh (β + s)) - p3 (tanh (β - s))| ≤ 32 * s := fun s hs => by
      have := abs_le_of_deriv (g := fun s => p3 (tanh (β + s)) - p3 (tanh (β - s)))
        (g' := fun s => p4 (tanh (β + s)) + p4 (tanh (β - s))) (k := 0) (C := 32) (by simp)
        (fun s => by exact ((shift d3 β s).1.fun_sub (shift d3 β s).2).congr_deriv (by ring))
        (fun s _ => by
          have := (abs_add_le _ _).trans (add_le_add (abs_p4_le (β + s)) (abs_p4_le (β - s)))
          simpa using this.trans (by norm_num)) hs
      simpa using this
    have h1 : ∀ s, 0 ≤ s → |p1 (tanh (β + s)) - p1 (tanh (β - s)) -
        s * (p2 (tanh (β + s)) + p2 (tanh (β - s)))| ≤ 32 * s ^ 3 / 3 := fun s hs => by
      have := abs_le_of_deriv (g := fun s => p1 (tanh (β + s)) - p1 (tanh (β - s)) -
          s * (p2 (tanh (β + s)) + p2 (tanh (β - s))))
        (g' := fun s => -s * (p3 (tanh (β + s)) - p3 (tanh (β - s)))) (k := 2) (C := 32) (by simp)
        (fun s => (((shift d1 β s).1.fun_sub (shift d1 β s).2).fun_sub
            ((hasDerivAt_id' s).fun_mul ((shift d2 β s).1.fun_add (shift d2 β s).2))).congr_deriv (by ring))
        (fun s hs => by
          rw [abs_mul, abs_neg, abs_of_nonneg hs]
          nlinarith [mul_le_mul_of_nonneg_left (h3 s hs) hs]) hs
      norm_num at this ⊢; exact this
    have := abs_le_of_deriv (g := E β) (k := 4) (C := 32 / 9) (g' := fun s => EE 1 s β) (by simp [E])
      (fun s => EE_deriv 0 (by norm_num) β s)
      (fun s hs => by
        simp only [EE]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / 3)]
        nlinarith [mul_le_mul_of_nonneg_left (h1 s hs) (by positivity : 0 ≤ s / 3)]) hs
    norm_num at this
    linarith
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]; exact pos s h
  · have e : E β s = -E β (-s) := by simp only [E, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [e, abs_neg, abs_of_nonpos h]; exact pos (-s) (by linarith)

/-! ### The step on the Gaussian -/

section gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_L0 {n : WithTop ℕ∞} : ContDiff ℝ n (L0 : E → ℝ) := by
  unfold L0
  exact ((contDiff_norm_sq ℝ).div_const 2).add contDiff_const

variable [FiniteDimensional ℝ E]

theorem scr_L0 : scr (L0 : E → ℝ) = fun x => -x := by
  funext x
  have := (FlowVarW.score_L0 (E := E)).grad x
  rw [scr, this.gradient, neg_neg]

theorem Hess_L0 (x : E) : Hess (L0 : E → ℝ) x = ContinuousLinearMap.id ℝ E := by
  have : gradient (L0 : E → ℝ) = id := by
    funext x
    have := congrFun (scr_L0 (E := E)) x
    rw [scr, neg_inj] at this
    exact this
  rw [Hess, this]; exact fderiv_id

/-- `φ^DKD = -1/24 + c m/12` on the Gaussian. -/
theorem phiD_L0 (z : Phase E) : phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2 =
    -(1 / 24) + (cod E : ℝ)⁻¹ / 12 * mm z := by
  have h1 : ⟪(z.2 : E), Hess L0 z.1 z.2⟫ = 1 := by
    rw [Hess_L0, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, norm_dir]; norm_num
  rw [phiD, h1, perp_eq, scr_L0, norm_neg, inner_neg_left, neg_sq, mm, qq]; ring

/-- The defect of a density `e^{-L - h² φ}`. -/
theorem defect_dens (L : E → ℝ) (φ : Phase E → ℝ) (h : ℝ) (F : E → E) (l : List Sub) (z : Phase E) :
    defect (dens L φ h) F l z =
      L (st F l z).1 - L z.1 + cod E * lt F l z + h ^ 2 * (φ (st F l z) - φ z) := by
  rw [defect, dens, dens, jac, ← exp_add, ← exp_add, ← exp_add, ← exp_sub, log_exp]; ring

/-- The defect of `ρ_h` under one DKD step on the Gaussian. -/
noncomputable def dg (h : ℝ) (z : Phase E) : ℝ :=
  defect (dens L0 (fun z => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) h) (fld (scr L0)) (DKD h) z

/-- The midpoint of the step. -/
noncomputable def mid (h : ℝ) (z : Phase E) : E := z.1 + (h / 2) • (z.2 : E)

/-- The new direction. -/
noncomputable def dirK (h : ℝ) (z : Phase E) : Dir E := KK (h • fld (scr L0) (mid h z)) z.2

theorem step_eq (h : ℝ) (z : Phase E) : st (fld (scr L0)) (DKD h) z =
    (mid h z + (h / 2) • (dirK h z : E), dirK h z) ∧
    lt (fld (scr L0)) (DKD h) z = log (ZK (h • fld (scr L0) (mid h z)) z.2) := by
  refine ⟨rfl, ?_⟩
  change 0 + (log (ZK (h • fld (scr L0) (mid h z)) z.2) + (0 + 0)) = _
  ring

omit [FiniteDimensional ℝ E] in
theorem split_sq (y : E) (a : ℝ) (u : Dir E) : ‖y + a • (u : E)‖ ^ 2 = ‖y‖ ^ 2 + 2 * a * ⟪y, (u : E)⟫ + a ^ 2 ∧
    ⟪y + a • (u : E), (u : E)⟫ = ⟪y, (u : E)⟫ + a := by
  constructor
  · rw [norm_add_sq_real, norm_smul, norm_dir, mul_one, inner_smul_right, Real.norm_eq_abs, sq_abs]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir]; ring

/-- The defect through the midpoint `y`: `p = y·u`, `p' = y·u'`. -/
theorem dg_eq (h : ℝ) (z : Phase E) : dg h z = h / 2 * (⟪mid h z, (dirK h z : E)⟫ + ⟪mid h z, (z.2 : E)⟫) +
    cod E * log (ZK (h • fld (scr L0) (mid h z)) z.2) +
    h ^ 2 * ((cod E : ℝ)⁻¹ / 12) * (⟪mid h z, (z.2 : E)⟫ ^ 2 - ⟪mid h z, (dirK h z : E)⟫ ^ 2) := by
  obtain ⟨e1, e2⟩ := step_eq h z
  have hx : z.1 = mid h z + (-(h / 2)) • (z.2 : E) := by rw [mid]; module
  obtain ⟨a1, a2⟩ := split_sq (mid h z) (-(h / 2)) z.2
  obtain ⟨b1, b2⟩ := split_sq (mid h z) (h / 2) (dirK h z)
  have hz : ‖z.1‖ ^ 2 = ‖mid h z‖ ^ 2 + 2 * -(h / 2) * ⟪mid h z, (z.2 : E)⟫ + (-(h / 2)) ^ 2 := by
    rw [← a1, ← hx]
  have hq : ⟪z.1, (z.2 : E)⟫ = ⟪mid h z, (z.2 : E)⟫ + -(h / 2) := by rw [← a2, ← hx]
  rw [dg, defect_dens]
  simp only [phiD_L0]
  rw [e1, e2]
  simp only [L0, mm, qq]
  rw [hz, hq, b1, b2]; ring

/-- The bending vector is a multiple of the unit vector `e = y/|y|`. -/
theorem bend (h : ℝ) {y : E} (hy : y ≠ 0) : h • fld (scr L0) y =
    (-(h * (cod E : ℝ)⁻¹ * ‖y‖)) • (‖y‖⁻¹ • y) := by
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [scr_L0, fld, smul_smul, smul_smul, neg_mul, mul_assoc, mul_inv_cancel₀ this, mul_one]; module

/-- On a ray through the origin the step moves along the ray and the defect vanishes. -/
theorem dg_axis (h : ℝ) (hc : (cod E : ℝ) ≠ 0) (z : Phase E) (ha : ⟪mid h z, (z.2 : E)⟫ ^ 2 = ‖mid h z‖ ^ 2) :
    dg h z = 0 := by
  rw [dg_eq]
  rcases eq_or_ne (mid h z) 0 with h0 | h0
  · have : dirK h z = z.2 := by rw [dirK, h0, scr_L0, fld, neg_zero, smul_zero, smul_zero, KK_zero]
    rw [this, h0, scr_L0, fld, neg_zero, smul_zero, smul_zero]
    simp [ZK, Z]
  set y := mid h z with hy
  have r0 : 0 < ‖y‖ := norm_pos_iff.mpr h0
  set δ := h * (cod E : ℝ)⁻¹ * ‖y‖ with hδ
  have he : ‖‖y‖⁻¹ • y‖ = 1 := (polar h0).1
  have hw : h • fld (scr L0) y = (-δ) • (‖y‖⁻¹ • y) := bend h h0
  set e := ‖y‖⁻¹ • y with hedef
  have hye : y = ‖y‖ • e := (polar h0).2.symm
  have aa : ⟪(z.2 : E), e⟫ ^ 2 = 1 := by
    rw [hedef, inner_smul_right, real_inner_comm, mul_pow, ha]; field_simp
  have k1 := RadialLaw.ZK_axis he (-δ) z.2
  have k2 := RadialLaw.inner_KK_axis he (-δ) z.2
  have k3 : dirK h z = KK ((-δ) • e) z.2 := by rw [dirK, ← hy, hw]
  have p1 : ⟪y, (z.2 : E)⟫ = ‖y‖ * ⟪(z.2 : E), e⟫ := by
    conv_lhs => rw [hye]
    rw [real_inner_smul_left, real_inner_comm]
  have p2 : ⟪y, (dirK h z : E)⟫ = ‖y‖ * ⟪(KK ((-δ) • e) z.2 : E), e⟫ := by
    conv_lhs => rw [hye]
    rw [real_inner_smul_left, real_inner_comm, k3]
  rw [hw, p1, p2, k1, k2, cosh_neg, sinh_neg]
  have ch := cosh_sub_sinh δ
  have ch' := cosh_add_sinh δ
  have hh : h = δ * cod E / ‖y‖ := by rw [hδ]; field_simp
  rcases mul_self_eq_one_iff.mp ((sq _).symm.trans aa) with h1 | h1
  · rw [h1]
    have e1 : cosh δ + 1 * -sinh δ = exp (-δ) := by rw [← ch]; ring
    have e2 : (1 * cosh δ + -sinh δ) / (cosh δ + 1 * -sinh δ) = 1 := by
      rw [show 1 * cosh δ + -sinh δ = cosh δ + 1 * -sinh δ by ring, e1, div_self (exp_pos _).ne']
    rw [e2, e1, log_exp, hh]; field_simp; ring
  · rw [h1]
    have e1 : cosh δ + -1 * -sinh δ = exp δ := by rw [← ch']; ring
    have e2 : (-1 * cosh δ + -sinh δ) / (cosh δ + -1 * -sinh δ) = -1 := by
      rw [show -1 * cosh δ + -sinh δ = -(cosh δ + -1 * -sinh δ) by ring, e1, neg_div, div_self (exp_pos _).ne']
    rw [e2, e1, log_exp, hh]; field_simp; ring

theorem GamR_eq (δ β : ℝ) : GamR δ β = EnergyIdentity.E β (δ / 2) := by
  have h := rapidity_dm zero_le_one δ β
  rw [sqrt_one, one_mul, one_mul, one_mul] at h
  rw [GamR, ← h]; simp only [Gam, EnergyIdentity.E, p1]; ring

/-- The energy and the change of `φ` in the rapidity. -/
theorem rapid_calc {n r : ℝ} (hn : n ≠ 0) (hr : 0 ≤ r) (h β : ℝ) :
    h / 2 * (r * tanh (β - h * n⁻¹ * r / 2) + r * tanh (β + h * n⁻¹ * r / 2)) +
      n * log (cosh (h * n⁻¹ * r) - tanh (β + h * n⁻¹ * r / 2) * sinh (h * n⁻¹ * r)) +
      h ^ 2 * (n⁻¹ / 12) * ((r * tanh (β + h * n⁻¹ * r / 2)) ^ 2 - (r * tanh (β - h * n⁻¹ * r / 2)) ^ 2) =
    n * EnergyIdentity.E β (h * n⁻¹ * r / 2) := by
  have sq : √(r ^ 2) = r := sqrt_sq hr
  have i1 := rapidity_energy (P := r ^ 2) (h := h) (inv_ne_zero hn) β
  have i2 := energy_identity (P := r ^ 2) (h := h) (sq_nonneg _) (inv_ne_zero hn) β
  simp only [sq, one_div, inv_inv] at i1 i2
  rw [← GamR_eq]
  rw [Gam] at i2
  linear_combination i1 + i2

/-- Off the rays through the origin the defect is `(D-1) Γ_r(δ, β)`, `δ = h c |y|`, where `β` is the rapidity
with `y·u = |y| tanh (β + δ/2)`. -/
theorem dg_rapidity (h : ℝ) (hc : (cod E : ℝ) ≠ 0) (z : Phase E) (h0 : mid h z ≠ 0) (β : ℝ)
    (hβ : ⟪mid h z, (z.2 : E)⟫ = ‖mid h z‖ * tanh (β + h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2)) :
    dg h z = cod E * EnergyIdentity.E β (h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) := by
  rw [dg_eq]
  set y := mid h z with hy
  have r0 : 0 < ‖y‖ := norm_pos_iff.mpr h0
  set δ := h * (cod E : ℝ)⁻¹ * ‖y‖ with hδ
  have he : ‖‖y‖⁻¹ • y‖ = 1 := (polar h0).1
  have hw : h • fld (scr L0) y = (-δ) • (‖y‖⁻¹ • y) := bend h h0
  set e := ‖y‖⁻¹ • y with hedef
  have hye : y = ‖y‖ • e := (polar h0).2.symm
  have k1 := RadialLaw.ZK_axis he (-δ) z.2
  have k2 := RadialLaw.inner_KK_axis he (-δ) z.2
  have k3 : dirK h z = KK ((-δ) • e) z.2 := by rw [dirK, ← hy, hw]
  have p1 : ⟪(z.2 : E), e⟫ = tanh (β + δ / 2) := by
    rw [hedef, inner_smul_right, real_inner_comm, hβ]; field_simp
  have k5 : ⟪(KK ((-δ) • e) z.2 : E), e⟫ = tanh (β - δ / 2) := by
    rw [k2, p1, cosh_neg, sinh_neg, ← rapidity_kick δ β, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have p2 : ⟪y, (dirK h z : E)⟫ = ‖y‖ * tanh (β - δ / 2) := by
    rw [k3, ← k5]
    conv_lhs => rw [hye]
    rw [real_inner_smul_left, real_inner_comm]
  have k4 : ZK ((-δ) • e) z.2 = cosh δ - tanh (β + δ / 2) * sinh δ := by
    rw [k1, p1, cosh_neg, sinh_neg]; ring
  rw [hw, hβ, p2, k4]
  exact rapid_calc hc r0.le h β

/-! ### The bound at every point -/

omit [FiniteDimensional ℝ E] in
theorem mm_mid (h : ℝ) (z : Phase E) : ‖mid h z‖ ^ 2 - ⟪mid h z, (z.2 : E)⟫ ^ 2 = mm z := by
  obtain ⟨a, b⟩ := split_sq z.1 (h / 2) z.2
  rw [mid, a, b, mm, qq]; ring

omit [FiniteDimensional ℝ E] in
theorem mm_nn (z : Phase E) : 0 ≤ mm z ∧ mm z ≤ ‖z.1‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm z.1 (z.2 : E)
  rw [norm_dir, mul_one] at h1
  have h2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  exact ⟨by rw [mm, qq]; linarith, by rw [mm]; linarith [sq_nonneg (qq z)]⟩

/-- If `x` is not parallel to `u`, the midpoint is not zero and has a rapidity. -/
theorem exists_rapidity (h : ℝ) (z : Phase E) (hm : 0 < mm z) : mid h z ≠ 0 ∧
    |⟪mid h z, (z.2 : E)⟫ / ‖mid h z‖| < 1 ∧
    ⟪mid h z, (z.2 : E)⟫ = ‖mid h z‖ * tanh (artanh (⟪mid h z, (z.2 : E)⟫ / ‖mid h z‖) -
      h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2 + h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) := by
  have e := mm_mid h z
  have h1 : ⟪mid h z, (z.2 : E)⟫ ^ 2 < ‖mid h z‖ ^ 2 := by linarith
  have h2 : 0 < ‖mid h z‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at h1
    nlinarith [sq_nonneg ⟪mid h z, (z.2 : E)⟫]
  have h3 : |⟪mid h z, (z.2 : E)⟫ / ‖mid h z‖| < 1 := by
    rw [abs_div, abs_of_pos h2, div_lt_one h2]
    exact abs_lt_of_sq_lt_sq h1 h2.le
  refine ⟨norm_pos_iff.mp h2, h3, ?_⟩
  rw [sub_add_cancel, tanh_artanh ⟨by linarith [(abs_lt.mp h3).1], (abs_lt.mp h3).2⟩]
  field_simp

/-- The defect of `ρ_h` under one DKD step on the Gaussian is at most `c⁴ |h|⁵ |y|⁵ / 45` at every point and for
every `h`, where `y = x + (h/2) u` is the midpoint. -/
theorem dg_le (h : ℝ) (hc : (cod E : ℝ) ≠ 0) (z : Phase E) :
    |dg h z| ≤ (cod E : ℝ)⁻¹ ^ 4 / 45 * |h| ^ 5 * ‖mid h z‖ ^ 5 := by
  rcases (mm_nn z).1.eq_or_lt with h0 | h0
  · rw [dg_axis h hc z (by linarith [mm_mid h z]), abs_zero]; positivity
  obtain ⟨h1, -, h2⟩ := exists_rapidity h z h0
  rw [dg_rapidity h hc z h1 _ h2, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_E_le' _ _) (Nat.cast_nonneg _)).trans_eq ?_
  rw [abs_div, abs_mul, abs_mul, abs_inv, Nat.abs_cast, abs_norm, abs_two]
  field_simp
  ring

/-! ### The coefficient of `h⁵` and the correction `φ₄` -/

/-- `𝔡₅ = (c⁴/90) q m (q² - 2m)`. -/
noncomputable def d5' (z : Phase E) : ℝ := (cod E : ℝ)⁻¹ ^ 4 / 90 * qq z * mm z * (qq z ^ 2 - 2 * mm z)

/-- `φ₄ = (c²/360) m (2 + c m - 2 c q²)`. -/
noncomputable def phi4 (z : Phase E) : ℝ :=
  (cod E : ℝ)⁻¹ ^ 2 / 360 * mm z * (2 + (cod E : ℝ)⁻¹ * mm z - 2 * (cod E : ℝ)⁻¹ * qq z ^ 2)

theorem mid_lim (z : Phase E) : Tendsto (fun h => mid h z) (𝓝 0) (𝓝 z.1) := by
  have : Continuous fun h : ℝ => mid h z := by unfold mid; fun_prop
  simpa [mid] using this.tendsto 0

/-- The coefficient of `h⁵` at every point. -/
theorem dg_lim (hc : (cod E : ℝ) ≠ 0) (z : Phase E) :
    Tendsto (fun h => dg h z / h ^ 5) (𝓝[≠] 0) (𝓝 (d5' z)) := by
  rcases (mm_nn z).1.eq_or_lt with h0 | h0
  · have e : (fun h => dg h z / h ^ 5) = fun _ => 0 := funext fun h => by
      rw [dg_axis h hc z (by linarith [mm_mid h z]), zero_div]
    rw [e, d5', ← h0]; simp
  have l0 := mid_lim z
  have ln : Tendsto (fun h => ‖mid h z‖) (𝓝 0) (𝓝 ‖z.1‖) := l0.norm
  have li : Tendsto (fun h => ⟪mid h z, (z.2 : E)⟫) (𝓝 0) (𝓝 (qq z)) := l0.inner tendsto_const_nhds
  have hR : 0 < ‖z.1‖ ^ 2 := h0.trans_le (mm_nn z).2
  have hR' : ‖z.1‖ ≠ 0 := fun h => by rw [h] at hR; norm_num at hR
  have lr := li.div ln hR'
  have r1 : |qq z / ‖z.1‖| < 1 := by
    have h1 := (exists_rapidity 0 z h0).2.1
    simpa [mid, qq] using h1
  have la : Tendsto (fun h => artanh (⟪mid h z, (z.2 : E)⟫ / ‖mid h z‖)) (𝓝 0) (𝓝 (artanh (qq z / ‖z.1‖))) := by
    have hI : qq z / ‖z.1‖ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp r1
    have h1 : ∀ᶠ x in 𝓝 (qq z / ‖z.1‖), artanh x = 1 / 2 * log ((1 + x) / (1 - x)) := by
      filter_upwards [Ioo_mem_nhds hI.1 hI.2] with x hx
      exact artanh_eq_half_log (Ioo_subset_Icc_self hx)
    have h2 : ContinuousAt (fun x : ℝ => 1 / 2 * log ((1 + x) / (1 - x))) (qq z / ‖z.1‖) := by
      have a1 : 0 < 1 + qq z / ‖z.1‖ := by linarith [hI.1]
      have a2 : 0 < 1 - qq z / ‖z.1‖ := by linarith [hI.2]
      have a3 : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) (qq z / ‖z.1‖) :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) a2.ne'
      exact continuousAt_const.mul (a3.log (div_pos a1 a2).ne')
    exact (h2.congr (h1.mono fun _ h => h.symm)).tendsto.comp lr
  have ls : Tendsto (fun h : ℝ => h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) (𝓝 0) (𝓝 0) := by
    have := ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (cod E : ℝ)⁻¹).mul ln |>.div_const 2
    simpa using this
  set β : ℝ → ℝ := fun h => artanh (⟪mid h z, (z.2 : E)⟫ / ‖mid h z‖) - h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2 with hβ
  have lb : Tendsto β (𝓝 0) (𝓝 (artanh (qq z / ‖z.1‖))) := by simpa using la.sub ls
  have key : Tendsto (fun h => EnergyIdentity.E (β h) (h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) / h ^ 5 -
      -(2 / 45) * p4 (tanh (β h)) * ((cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) ^ 5) (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set A := ((cod E : ℝ)⁻¹ * (‖z.1‖ + 1) / 2) ^ 5 with hA
    have hApos : 0 < A := by
      have : 0 < (cod E : ℝ)⁻¹ := by positivity
      positivity
    have h1 := (ls.prodMk_nhds lb).eventually (E_lim (artanh (qq z / ‖z.1‖)) (ε / (2 * A)) (by positivity))
    have h2 : ∀ᶠ h in 𝓝 (0 : ℝ), ‖mid h z‖ < ‖z.1‖ + 1 := ln.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with h a1 a2 a3
    have a3 : h ≠ 0 := a3
    have h5 : 0 < |h| ^ 5 := by have := abs_pos.mpr a3; positivity
    rw [Real.dist_eq, sub_zero]
    have e1 : EnergyIdentity.E (β h) (h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) / h ^ 5 -
        -(2 / 45) * p4 (tanh (β h)) * ((cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) ^ 5 =
        (EnergyIdentity.E (β h) (h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) -
          -(2 / 45) * p4 (tanh (β h)) * (h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) ^ 5) / h ^ 5 := by
      field_simp
    rw [e1, abs_div, abs_pow, div_lt_iff₀ h5]
    have e2 : |h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2| ^ 5 ≤ |h| ^ 5 * A := by
      rw [hA, ← mul_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 5
      rw [abs_div, abs_mul, abs_mul, abs_inv, Nat.abs_cast, abs_norm, abs_two]
      rw [mul_assoc, mul_div_assoc]
      have : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
      gcongr
    calc _ ≤ ε / (2 * A) * |h * (cod E : ℝ)⁻¹ * ‖mid h z‖ / 2| ^ 5 := a1
      _ ≤ ε / (2 * A) * (|h| ^ 5 * A) := by gcongr
      _ = ε / 2 * |h| ^ 5 := by field_simp
      _ < ε * |h| ^ 5 := by nlinarith
  have lim2 : Tendsto (fun h => -(2 / 45) * p4 (tanh (β h)) * ((cod E : ℝ)⁻¹ * ‖mid h z‖ / 2) ^ 5) (𝓝[≠] 0)
      (𝓝 (-(2 / 45) * p4 (qq z / ‖z.1‖) * ((cod E : ℝ)⁻¹ * ‖z.1‖ / 2) ^ 5)) := by
    have c4 : Continuous p4 := by unfold p4; fun_prop
    have t1 := (c4.comp continuous_tanh').continuousAt.tendsto.comp lb
    simp only [Function.comp_def, tanh_artanh (abs_lt.mp r1)] at t1
    exact ((t1.const_mul _).mul (((ln.const_mul _).div_const 2).pow 5)).mono_left nhdsWithin_le_nhds
  have fin := (key.add lim2).const_mul (cod E : ℝ)
  rw [zero_add] at fin
  refine (fin.congr fun h => ?_).trans_eq ?_
  · obtain ⟨h1, -, h2⟩ := exists_rapidity h z h0
    rw [dg_rapidity h hc z h1 _ h2, sub_add_cancel]
    exact (mul_div_assoc _ _ _).symm
  · congr 1
    have e : mm z = ‖z.1‖ ^ 2 - qq z ^ 2 := rfl
    rw [d5', e, p4]; field_simp; ring

/-! ### `rem:h4` on compact sets -/

theorem dg_dfc (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (z : Phase E) :
    dg h z = (pr (tgt (L := (L0 : E → ℝ)) contDiff_L0) (cod_ne hD)).dfc (alpha (DKD 1)) (beta (DKD 1)) (DKD 1) h z := by
  rw [← shadowDefect_eq contDiff_L0 hD, shadowDefect, const_DKD.1, const_DKD.2, funext (phiD_eq (L := (L0 : E → ℝ))),
    ← DKD_scale]
  rfl

theorem contDiff_scr {n : WithTop ℕ∞} : ContDiff ℝ n (scr (L0 : E → ℝ)) := by
  rw [scr_L0]; exact contDiff_neg

/-- `φ₄` on `E × E`. -/
noncomputable def phi4T (p : E × E) : ℝ :=
  (cod E : ℝ)⁻¹ ^ 2 / 360 * (‖p.1‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) *
    (2 + (cod E : ℝ)⁻¹ * (‖p.1‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) - 2 * (cod E : ℝ)⁻¹ * ⟪p.1, p.2⟫ ^ 2)

theorem contDiff_phi4T {n : WithTop ℕ∞} : ContDiff ℝ n (phi4T (E := E)) := by
  have h1 : ContDiff ℝ n fun p : E × E => ⟪p.1, p.2⟫ ^ 2 := (contDiff_fst.inner ℝ contDiff_snd).pow 2
  have h2 : ContDiff ℝ n fun p : E × E => ‖p.1‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2 := (contDiff_fst.norm_sq ℝ).sub h1
  exact (contDiff_const.mul h2).mul ((contDiff_const.add (contDiff_const.mul h2)).sub (contDiff_const.mul h1))

/-- A smooth function of the state after a step has a uniform Taylor expansion. -/
theorem exp_obs {L : E → ℝ} {s : E → E} (h : Tgt L s) (hc : (cod E : ℝ) ≠ 0) {n : ℕ} (hL : ContDiff ℝ n L)
    (hs : ContDiff ℝ n s) {g : E × E → ℝ} (hg : ContDiff ℝ n g) (l : List Sub) {K : Set (Phase E)} (hK : IsCompact K) :
    Exp K n fun z t => g (FlowMap.emb ((pr h hc).run t l z)) - g (FlowMap.emb z) := by
  have h1 := (contDiff_runT hL hs l (contDiff_snd (E := E × E) (F := ℝ)) contDiff_fst).1
  have h3 : ContDiff ℝ n fun p : (E × E) × ℝ => g (runT s p.2 l p.1) - g p.1 := (hg.comp h1).sub (hg.comp contDiff_fst)
  have h2 := exists_exp (hK.image continuous_emb) n
    (fun p : (E × E) × ℝ => g (runT s p.2 l p.1) - g p.1) fun p _ t _ => h3.contDiffAt
  exact (h2.comp continuous_emb fun z hz => mem_image_of_mem _ hz).congr fun z _ t _ => by
    rw [(runT_emb h hc t l z).1]

theorem deriv_of_jet {f : ℝ → ℝ} {a d : ℝ} (h : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ t, f t = a + t * (d + ε t)) :
    HasDerivAt f d 0 := by
  obtain ⟨ε, h1, h2⟩ := h
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have := (h1.const_add d).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [zero_add, h2, h2, smul_eq_mul]; field_simp; ring

/-- `φ₄` along the step: `φ₄(Ψ_h z) - φ₄(z) = -h 𝔡₅(z) + o(h)`. -/
theorem phi4_lim (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) :
    HasDerivAt (fun h => phi4 (st (fld (scr L0)) (DKD h) z)) (-d5' z) 0 := by
  set P := pr (tgt (L := (L0 : E → ℝ)) contDiff_L0) (cod_ne hD) with hP
  have hc := cod_ne hD
  have hf : ∀ x : E, fderiv ℝ (scr (L0 : E → ℝ)) x = -ContinuousLinearMap.id ℝ E := fun x => by
    rw [scr_L0]; exact (hasFDerivAt_id x).neg.fderiv
  have eq : ∀ y : Phase E, P.q y = -qq y := fun y => by
    change ⟪scr L0 y.1, (y.2 : E)⟫ = _
    rw [scr_L0, inner_neg_left]; rfl
  have eA : ∀ y : Phase E, P.qA y = -1 := fun y => by
    change ⟪fderiv ℝ (scr L0) y.1 (y.2 : E), (y.2 : E)⟫ = _
    rw [hf]
    change ⟪-(y.2 : E), (y.2 : E)⟫ = _
    rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have eB : ∀ y : Phase E, P.qB y = (cod E : ℝ)⁻¹ * mm y := fun y => by
    change (cod E : ℝ)⁻¹ * (‖scr L0 y.1‖ ^ 2 - ⟪scr L0 y.1, (y.2 : E)⟫ ^ 2) = _
    rw [scr_L0, norm_neg, inner_neg_left, neg_sq]; rfl
  have run : ∀ h, st (fld (scr L0)) (DKD h) z = P.run h (DKD 1) z := fun h => by
    rw [(run_eq (tgt (L := (L0 : E → ℝ)) contDiff_L0) hc h (DKD 1) z).1, ← DKD_scale]
  have J := jet_word P (DKD 1) z
  rw [path_DKD] at J
  -- `B q` along the flow: `(A + B) B q = 2 c² q m`
  have e2 : P.qAB z + P.qBB z = 2 * (cod E : ℝ)⁻¹ ^ 2 * qq z * mm z := by
    change 2 * (cod E : ℝ)⁻¹ * (⟪fderiv ℝ (scr L0) z.1 (z.2 : E), scr L0 z.1⟫ -
      ⟪scr L0 z.1, (z.2 : E)⟫ * ⟪fderiv ℝ (scr L0) z.1 (z.2 : E), (z.2 : E)⟫) +
      -(2 * (cod E : ℝ)⁻¹ ^ 2 * ⟪scr L0 z.1, (z.2 : E)⟫ * (‖scr L0 z.1‖ ^ 2 - ⟪scr L0 z.1, (z.2 : E)⟫ ^ 2)) = _
    rw [hf]
    change 2 * (cod E : ℝ)⁻¹ * (⟪-(z.2 : E), scr L0 z.1⟫ - ⟪scr L0 z.1, (z.2 : E)⟫ * ⟪-(z.2 : E), (z.2 : E)⟫) + _ = _
    rw [scr_L0, inner_neg_neg, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq, norm_dir, norm_neg,
      real_inner_comm, mm, qq]
    ring
  -- first derivatives of `q` and `m` at `h = 0`
  have dq : HasDerivAt (fun h => qq (P.run h (DKD 1) z)) (1 - (cod E : ℝ)⁻¹ * mm z) 0 := by
    obtain ⟨ε, h1, h2⟩ := J.jq
    refine deriv_of_jet (a := qq z) ⟨fun h => -(h * ((1 ^ 2 * P.qAA z + 2 * 1 * 1 * P.qAB z + 1 ^ 2 * P.qBB z) / 2 + ε h)),
      ?_, fun h => ?_⟩
    · have := ((tendsto_id (x := 𝓝 (0 : ℝ))).mul (h1.const_add
        ((1 ^ 2 * P.qAA z + 2 * 1 * 1 * P.qAB z + 1 ^ 2 * P.qBB z) / 2))).neg
      simpa using this
    · have := h2 h
      simp only [eq, eA, eB] at this
      linear_combination -this
  have dm : HasDerivAt (fun h => mm (P.run h (DKD 1) z)) (2 * (cod E : ℝ)⁻¹ * qq z * mm z) 0 := by
    obtain ⟨ε, h1, h2⟩ := J.jB
    refine deriv_of_jet (a := mm z) ⟨fun h => cod E * ε h, by simpa using h1.const_mul (cod E : ℝ), fun h => ?_⟩
    have h3 := h2 h
    simp only [eB, one_mul, e2] at h3
    have h4 : mm (P.run h (DKD 1) z) = cod E * ((cod E : ℝ)⁻¹ * mm (P.run h (DKD 1) z)) := by field_simp
    rw [h4, h3]; field_simp
  have z0 : P.run 0 (DKD 1) z = z := run_zero P _ z
  have fin := (dm.const_mul ((cod E : ℝ)⁻¹ ^ 2 / 360)).fun_mul
    (((dm.const_mul (cod E : ℝ)⁻¹).const_add 2).fun_sub ((dq.fun_pow 2).const_mul (2 * (cod E : ℝ)⁻¹)))
  simp only [z0] at fin
  have e3 : (fun h => phi4 (st (fld (scr L0)) (DKD h) z)) = fun h => phi4 (P.run h (DKD 1) z) :=
    funext fun h => by rw [run]
  rw [e3]
  refine fin.congr_deriv ?_
  rw [d5']; push_cast; ring

/-- The density `e^{-L - h² φ - h⁴ φ₄}` on the Gaussian. -/
noncomputable def dens4 (h : ℝ) (z : Phase E) : ℝ :=
  dens L0 (fun z => phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2) h z * exp (-(h ^ 4 * phi4 z))

theorem defect_dens4 (h : ℝ) (z : Phase E) : defect (dens4 h) (fld (scr L0)) (DKD h) z =
    dg h z + h ^ 4 * (phi4 (st (fld (scr L0)) (DKD h) z) - phi4 z) := by
  rw [dg, defect_dens, defect, dens4, dens4, dens, dens, jac]
  simp only [← exp_add, ← exp_sub]
  rw [log_exp]; ring

/-- `rem:h4`: on the Gaussian the defect of `ρ_h` is `h⁵ 𝔡₅ + O(h⁶)` on compact sets. -/
theorem gauss_fifth (hD : 2 ≤ Module.finrank ℝ E) {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ U, ∀ h, |h| ≤ 1 → |dg h z - d5' z * h ^ 5| ≤ C * |h| ^ 6 := by
  have h1 : Exp U 6 fun z h => dg h z := (exp_dfc (tgt (L := (L0 : E → ℝ)) contDiff_L0) (cod_ne hD) (n := 4)
    contDiff_L0 contDiff_scr (alpha (DKD 1)) (beta (DKD 1)) (DKD 1) hU).congr fun z _ h _ => (dg_dfc hD h z).symm
  refine leading (n := 5) h1 d5' fun z _ => ?_
  have := (dg_lim (cod_ne hD) z).sub_const (d5' z)
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  field_simp

/-- `rem:h4`: on the Gaussian the density `e^{-h² φ - h⁴ φ₄} ρ₀` has a one-step defect `O(h⁷)` on compact sets. -/
theorem gauss_phi4 (hD : 2 ≤ Module.finrank ℝ E) {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ U, ∀ h, |h| ≤ 1 → |defect (dens4 h) (fld (scr L0)) (DKD h) z| ≤ C * |h| ^ 7 := by
  have hL := tgt (L := (L0 : E → ℝ)) contDiff_L0
  have hc := cod_ne hD
  set P := pr hL hc with hP
  have run : ∀ h z, st (fld (scr L0)) (DKD h) z = P.run h (DKD 1) z := fun h z => by
    rw [(run_eq hL hc h (DKD 1) z).1, ← DKD_scale]
  have ex : ∀ K : Set (Phase E), IsCompact K → Exp K 7 fun z h => defect (dens4 h) (fld (scr L0)) (DKD h) z :=
    fun K hK => by
      have h1 := exp_dfc hL hc (n := 5) contDiff_L0 contDiff_scr (alpha (DKD 1)) (beta (DKD 1)) (DKD 1) hK
      have h2 := exp_obs hL hc (n := 3) contDiff_L0 contDiff_scr contDiff_phi4T (DKD 1) hK
      refine (h1.add h2.mul_var.mul_var.mul_var.mul_var).congr fun z _ h _ => ?_
      rw [defect_dens4, dg_dfc hD, run]
      change _ + h * (h * (h * (h * (phi4 _ - phi4 _)))) = _
      ring
  refine odd_gain (K := U) (K' := reach P (DKD 1) U) (n := 6) (m := 5) (by decide) (by omega)
    (ex _ (isCompact_reach P _ hU)) (subset_reach P _ U) (Ψ := fun t z => P.run t (DKD 1) z) (δ := 1) one_pos
    (fun z hz t ht => mem_reach P _ hz ht) (fun z _ => tendsto_run P _ z) (fun z _ => ?_) (fun z _ t => ?_)
  · have h1 := dg_lim hc z
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp (phi4_lim hD z))
    have h3 := h1.add h2
    rw [add_neg_cancel] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ht
    have z0 : st (fld (scr L0)) (DKD 0) z = z := by rw [run]; exact run_zero P _ z
    rw [defect_dens4, zero_add, z0, smul_eq_mul]; field_simp
  · have hrev : (DKD 1).reverse = DKD 1 := rfl
    have r1 := P.dfc_rev (alpha (DKD 1)) (beta (DKD 1)) hrev t z
    have r2 := P.run_rev t (DKD 1) z
    rw [hrev] at r2
    rw [defect_dens4, defect_dens4, dg_dfc hD, dg_dfc hD, run, run, r1, r2]
    ring

/-- `rem:h4`: on the Gaussian `F₃ = -(c²/6) q m`. -/
theorem F3_L0 (z : Phase E) : F3 (L0 : E → ℝ) z = -((cod E : ℝ)⁻¹ ^ 2 / 6) * qq z * mm z := by
  have hf : fderiv ℝ (scr (L0 : E → ℝ)) = fun _ => -ContinuousLinearMap.id ℝ E := funext fun x => by
    rw [scr_L0]; exact (hasFDerivAt_id x).neg.fderiv
  have h3 : D3 (L0 : E → ℝ) z.1 z.2 = 0 := by
    rw [D3_eq contDiff_L0, q11, hf, fderiv_fun_const]
    change -⟪(0 : E), (z.2 : E)⟫ = 0
    rw [inner_zero_left, neg_zero]
  rw [F3, h3, Hess_L0, perp_eq, ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_dir, scr_L0, norm_neg, inner_neg_right, inner_neg_left, real_inner_comm, mm, qq]
  ring

/-- `rem:h4`: on the Gaussian the energy error of one DKD step is `-(c²/6) q m h³ + O(h⁴)` on compact sets. -/
theorem gauss_third (hD : 2 ≤ Module.finrank ℝ E) {U : Set (Phase E)} (hU : IsCompact U) :
    ∃ C, 0 ≤ C ∧ ∀ h, |h| ≤ 1 → ∀ z ∈ U,
      |defect (fun z : Phase E => exp (-L0 z.1)) (fld (scr L0)) (DKD h) z -
        -((cod E : ℝ)⁻¹ ^ 2 / 6) * qq z * mm z * h ^ 3| ≤ C * |h| ^ 4 := by
  obtain ⟨C, hC, hb⟩ := energy_DKD_third (L := (L0 : E → ℝ)) contDiff_L0 hD hU
  refine ⟨C, hC, fun h hh z hz => ?_⟩
  have := hb h hh z hz
  rwa [F3_L0, mul_comm (h ^ 3)] at this

end gauss

end RTS.ShadowGauss
