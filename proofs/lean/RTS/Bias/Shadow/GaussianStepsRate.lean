import RTS.Bias.Shadow.ShadowGaussianFourthOrder
import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# Second-order convergence of the DKD steps on the Gaussian (paper: proof of `thm:energy`(i))

`K` DKD steps of size `h = S/K ≤ 1` and the exact flow over the arc `S` give values of `m = |x|² - (x·u)²` that differ
by at most `C h² e^{a |x₀|}`, for every start (`rate`). The proof works with `(R, q) = (|x|², x·u)`: the local error of one
step is at most `15 ϱ⁴ h³` when `|x| + h ≤ ϱ` (`local_err`), and the field of `(R, q)` has the Lipschitz constant
`2 + 2ϱ` on `|q| ≤ ϱ` (`stable`).
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace
open RTS.ShadowTaylor RTS.ShadowDensity RTS.Sampler RTS.FlowSteps RTS.FlowMap RTS.ShadowThm RTS.GaussianStart
open RTS.ShadowGauss RTS.RadialChain

namespace RTS.ShadowRate

/-- Taylor's formula of order three. -/
theorem taylor3 {f f1 f2 f3 : ℝ → ℝ} {t M : ℝ} (hM : 0 ≤ M) (h0 : ∀ u, |u| ≤ |t| → HasDerivAt f (f1 u) u)
    (h1 : ∀ u, |u| ≤ |t| → HasDerivAt f1 (f2 u) u) (h2 : ∀ u, |u| ≤ |t| → HasDerivAt f2 (f3 u) u)
    (hb : ∀ u, |u| ≤ |t| → |f3 u| ≤ M) : |f t - (f 0 + t * f1 0 + t ^ 2 / 2 * f2 0)| ≤ M * |t| ^ 3 := by
  have a2 : ∀ u, |u| ≤ |t| → |f2 u - f2 0| ≤ M * |u| ^ 1 := fun u hu =>
    gain_abs (p := fun _ => f2 0) (p' := fun _ => 0) 0 hM (fun v hv => h2 v (hv.trans hu))
      (fun v => hasDerivAt_const v _) rfl fun v hv => by simpa using hb v (hv.trans hu)
  have a1 : ∀ u, |u| ≤ |t| → |f1 u - (f1 0 + u * f2 0)| ≤ M * |u| ^ 2 := fun u hu =>
    gain_abs (p := fun u => f1 0 + u * f2 0) (p' := fun _ => f2 0) 1 hM (fun v hv => h1 v (hv.trans hu))
      (fun v => by simpa using ((hasDerivAt_id v).mul_const (f2 0)).const_add (f1 0)) (by simp)
      fun v hv => a2 v (hv.trans hu)
  refine gain_abs (p := fun u => f 0 + u * f1 0 + u ^ 2 / 2 * f2 0) (p' := fun u => f1 0 + u * f2 0) 2 hM h0
    (fun v => ?_) (by simp) a1
  have := (((hasDerivAt_id v).mul_const (f1 0)).const_add (f 0)).fun_add
    ((((hasDerivAt_pow 2 v).div_const 2)).mul_const (f2 0))
  refine this.congr_deriv ?_
  norm_num

/-! ### The field of `(R, q)` -/

theorem lip_field {c ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (hϱ : 0 ≤ ϱ) :
    LipschitzOnWith (Real.toNNReal (2 + 2 * ϱ)) (SturmFlow.field c) {p : ℝ × ℝ | |p.2| ≤ ϱ} := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp p' hp' => ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have d1 : |p.1 - p'.1| ≤ dist p p' := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have d2 : |p.2 - p'.2| ≤ dist p p' := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have d0 : 0 ≤ dist p p' := dist_nonneg
  have hp : |p.2| ≤ ϱ := hp
  have hp' : |p'.2| ≤ ϱ := hp'
  have s : |p.2 + p'.2| ≤ 2 * ϱ := (abs_add_le _ _).trans (by linarith)
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]
    simp only [SturmFlow.field]
    rw [← mul_sub, abs_mul, abs_two]
    nlinarith
  · rw [Real.dist_eq]
    simp only [SturmFlow.field]
    have e : 1 - c * (p.1 - p.2 ^ 2) - (1 - c * (p'.1 - p'.2 ^ 2)) =
        c * (-(p.1 - p'.1) + (p.2 + p'.2) * (p.2 - p'.2)) := by ring
    rw [e, abs_mul, abs_of_nonneg c0]
    have h1 : |-(p.1 - p'.1) + (p.2 + p'.2) * (p.2 - p'.2)| ≤ dist p p' + 2 * ϱ * dist p p' := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul]
      gcongr
    calc _ ≤ 1 * (dist p p' + 2 * ϱ * dist p p') := mul_le_mul c1 h1 (abs_nonneg _) zero_le_one
      _ ≤ _ := by nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem abs_q_le (z : Phase E) : |(red z).2| ≤ ‖z.1‖ := by
  have h := abs_real_inner_le_norm z.1 (z.2 : E)
  rwa [norm_dir, mul_one] at h

variable [FiniteDimensional ℝ E]

/-- Two rays that start in `|x| ≤ ϱ - h` separate at the rate `2 + 2ϱ` in `(R, q)`. -/
theorem stable {c ϱ h : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 ≤ h) {z z' : Phase E} (hz : ‖z.1‖ + h ≤ ϱ)
    (hz' : ‖z'.1‖ + h ≤ ϱ) : dist (red (flow (pull c) h z)) (red (flow (pull c) h z')) ≤
      dist (red z) (red z') * exp ((2 + 2 * ϱ) * h) := by
  have hϱ : 0 ≤ ϱ := (add_nonneg (norm_nonneg _) h0).trans hz
  have r := isRay_flow (pull_lip (E := E) c)
  have D : ∀ z t, HasDerivAt (fun t => red (flow (pull c) t z)) (SturmFlow.field c (red (flow (pull c) t z))) t :=
    fun z t => red_deriv (r z) t
  have mem : ∀ z : Phase E, ‖z.1‖ + h ≤ ϱ → ∀ t ∈ Ico 0 h, red (flow (pull c) t z) ∈ {p : ℝ × ℝ | |p.2| ≤ ϱ} :=
    fun z hz t ht => by
      have h1 := norm_flow_le (pull_lip c) t z
      rw [abs_of_nonneg ht.1] at h1
      exact (abs_q_le _).trans (by linarith [ht.2])
  have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => SturmFlow.field c) (s := fun _ => {p : ℝ × ℝ | |p.2| ≤ ϱ})
    (K := Real.toNNReal (2 + 2 * ϱ)) (a := 0) (b := h) (δ := dist (red z) (red z')) (fun _ _ => lip_field c0 c1 hϱ)
    (fun t _ => (D z t).continuousAt.continuousWithinAt) (fun t _ => (D z t).hasDerivWithinAt) (mem z hz)
    (fun t _ => (D z' t).continuousAt.continuousWithinAt) (fun t _ => (D z' t).hasDerivWithinAt) (mem z' hz')
    (by simp only [flow_zero (pull_lip c)]; exact le_rfl) h ⟨h0, le_rfl⟩
  rwa [Real.coe_toNNReal _ (by positivity), sub_zero] at this

/-- The Taylor polynomials of `(R, q)` at the time `h`. -/
def TR (c h R q : ℝ) : ℝ := R + 2 * h * q + h ^ 2 * (1 - c * (R - q ^ 2))
def Tq (c h R q : ℝ) : ℝ := q + h * (1 - c * (R - q ^ 2)) - h ^ 2 * c ^ 2 * q * (R - q ^ 2)

/-- The exact flow through second order. -/
theorem flow_taylor {c ϱ h : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 ≤ h) (hϱ : 1 ≤ ϱ) {z : Phase E} (hz : ‖z.1‖ + h ≤ ϱ) :
    |(red (flow (pull c) h z)).1 - TR c h (red z).1 (red z).2| ≤ 4 * ϱ ^ 4 * h ^ 3 ∧
      |(red (flow (pull c) h z)).2 - Tq c h (red z).1 (red z).2| ≤ 8 * ϱ ^ 4 * h ^ 3 := by
  have r := isRay_flow (pull_lip (E := E) c) z
  set R : ℝ → ℝ := fun t => (red (flow (pull c) t z)).1 with hR
  set q : ℝ → ℝ := fun t => (red (flow (pull c) t z)).2 with hq
  have dR : ∀ t, HasDerivAt R (2 * q t) t := fun t => (red_deriv r t).fst
  have dq : ∀ t, HasDerivAt q (1 - c * (R t - q t ^ 2)) t := fun t => (red_deriv r t).snd
  have dm : ∀ t, HasDerivAt (fun t => R t - q t ^ 2) (2 * c * q t * (R t - q t ^ 2)) t := fun t =>
    ((dR t).fun_sub ((dq t).fun_pow 2)).congr_deriv (by push_cast; ring)
  have z0 : red (flow (pull c) 0 z) = red z := by rw [flow_zero (pull_lip c)]
  -- bounds along the ray
  have bd : ∀ t, |t| ≤ |h| → |q t| ≤ ϱ ∧ 0 ≤ R t - q t ^ 2 ∧ R t - q t ^ 2 ≤ ϱ ^ 2 := fun t ht => by
    rw [abs_of_nonneg h0] at ht
    have h1 := norm_flow_le (pull_lip c) t z
    have h2 : ‖(flow (pull c) t z).1‖ ≤ ϱ := by linarith
    refine ⟨(abs_q_le _).trans h2, sub_nonneg.mpr (red_mem _), ?_⟩
    have h3 : R t ≤ ϱ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith [sq_nonneg (q t)]
  have ϱ2 : 1 ≤ ϱ ^ 2 := one_le_pow₀ hϱ
  have p0 : 0 ≤ ϱ := by linarith
  have c2 : c ^ 2 ≤ 1 := pow_le_one₀ c0 c1
  have q2 : ∀ t, |t| ≤ |h| → q t ^ 2 ≤ ϱ ^ 2 := fun t ht => by
    rw [← sq_abs (q t)]; exact pow_le_pow_left₀ (abs_nonneg _) (bd t ht).1 2
  constructor
  · have := taylor3 (f := R) (f1 := fun t => 2 * q t) (f2 := fun t => 2 * (1 - c * (R t - q t ^ 2)))
      (f3 := fun t => -(4 * c ^ 2 * q t * (R t - q t ^ 2))) (t := h) (M := 4 * ϱ ^ 4) (by positivity) (fun t _ => dR t)
      (fun t _ => (dq t).const_mul 2)
      (fun t _ => (((dm t).const_mul c).const_sub 1).const_mul 2 |>.congr_deriv (by ring)) (fun t ht => by
        obtain ⟨b1, b2, b3⟩ := bd t ht
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * c ^ 2), abs_of_nonneg b2]
        have e1 : 4 * c ^ 2 * |q t| ≤ 4 * ϱ := by
          have := mul_le_mul c2 b1 (abs_nonneg _) zero_le_one
          nlinarith
        have e2 := mul_le_mul e1 b3 b2 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hϱ (by positivity : 0 ≤ ϱ ^ 3)])
    rw [abs_of_nonneg h0] at this
    have e : R 0 + h * (2 * q 0) + h ^ 2 / 2 * (2 * (1 - c * (R 0 - q 0 ^ 2))) = TR c h (red z).1 (red z).2 := by
      simp only [hR, hq, z0, TR]; ring
    rwa [e] at this
  · have := taylor3 (f := q) (f1 := fun t => 1 - c * (R t - q t ^ 2)) (f2 := fun t => -(2 * c ^ 2 * (q t * (R t - q t ^ 2))))
      (f3 := fun t => -(2 * c ^ 2 * ((1 - c * (R t - q t ^ 2)) * (R t - q t ^ 2) + 2 * c * q t ^ 2 * (R t - q t ^ 2))))
      (t := h) (M := 8 * ϱ ^ 4) (by positivity) (fun t _ => dq t)
      (fun t _ => ((dm t).const_mul c).const_sub 1 |>.congr_deriv (by ring))
      (fun t _ => (((dq t).fun_mul (dm t)).const_mul (2 * c ^ 2)).fun_neg.congr_deriv (by ring)) (fun t ht => by
        obtain ⟨-, b2, b3⟩ := bd t ht
        have b4 := q2 t ht
        set m := R t - q t ^ 2
        have e1 : |1 - c * m| ≤ 1 + ϱ ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [mul_nonneg c0 b2, mul_le_mul c1 b3 b2 zero_le_one]
        have e2 : |(1 - c * m) * m| ≤ (1 + ϱ ^ 2) * ϱ ^ 2 := by
          rw [abs_mul, abs_of_nonneg b2]; exact mul_le_mul e1 b3 b2 (by positivity)
        have e3 : |2 * c * q t ^ 2 * m| ≤ 2 * ϱ ^ 2 * ϱ ^ 2 := by
          rw [abs_mul, abs_of_nonneg b2, abs_of_nonneg (by positivity)]
          refine mul_le_mul ?_ b3 b2 (by positivity)
          nlinarith [mul_le_mul c1 b4 (sq_nonneg _) zero_le_one]
        have e4 := (abs_add_le ((1 - c * m) * m) (2 * c * q t ^ 2 * m)).trans (add_le_add e2 e3)
        rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2)]
        have e5 := mul_le_mul (by linarith : 2 * c ^ 2 ≤ 2) e4 (abs_nonneg _) zero_le_two
        refine e5.trans ?_
        nlinarith [mul_le_mul_of_nonneg_left ϱ2 (by positivity : 0 ≤ ϱ ^ 2)])
    rw [abs_of_nonneg h0] at this
    have e : q 0 + h * (1 - c * (R 0 - q 0 ^ 2)) + h ^ 2 / 2 * (-(2 * c ^ 2 * (q 0 * (R 0 - q 0 ^ 2)))) =
        Tq c h (red z).1 (red z).2 := by
      simp only [hR, hq, z0, Tq]; ring
    rwa [e] at this

/-! ### One DKD step -/

/-- The kick through second order: `p(t) = y·K_t u` with the field `-c y`. -/
theorem kick_taylor {c h ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (hh : 0 ≤ h) (y : E) (hy : ‖y‖ ≤ ϱ) (u : Dir E) :
    |⟪y, (KK (h • pull c y) u : E)⟫ - (⟪y, (u : E)⟫ - h * c * (‖y‖ ^ 2 - ⟪y, (u : E)⟫ ^ 2) -
      h ^ 2 * c ^ 2 * ⟪y, (u : E)⟫ * (‖y‖ ^ 2 - ⟪y, (u : E)⟫ ^ 2))| ≤ 6 * ϱ ^ 4 * h ^ 3 := by
  set p : ℝ → ℝ := fun t => ⟪y, (KK (t • pull c y) u : E)⟫ with hp
  set P := ‖y‖ ^ 2 with hP
  have dp : ∀ t, HasDerivAt p (-(c * (P - p t ^ 2))) t := fun t => by
    have := (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt t (AvgKick.hasDerivAt_KK (pull c y) u t)
    refine this.congr_deriv ?_
    change ⟪y, pull c y - ⟪(KK (t • pull c y) u : E), pull c y⟫ • (KK (t • pull c y) u : E)⟫ = _
    rw [inner_sub_right, inner_smul_right]
    simp only [pull, inner_smul_right, hp]
    rw [real_inner_self_eq_norm_sq, real_inner_comm y]; ring
  have pb : ∀ t, p t ^ 2 ≤ P := fun t => by
    have h := abs_real_inner_le_norm y (KK (t • pull c y) u : E)
    rw [norm_dir, mul_one] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have dP : ∀ t, HasDerivAt (fun t => P - p t ^ 2) (2 * c * p t * (P - p t ^ 2)) t := fun t =>
    (((dp t).fun_pow 2).const_sub P).congr_deriv (by push_cast; ring)
  have P0 : 0 ≤ P := by positivity
  have Pb : P ≤ ϱ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have := taylor3 (f := p) (f1 := fun t => -(c * (P - p t ^ 2))) (f2 := fun t => -(2 * c ^ 2 * (p t * (P - p t ^ 2))))
    (f3 := fun t => -(2 * c ^ 3 * ((P - p t ^ 2) * (3 * p t ^ 2 - P)))) (t := h) (M := 6 * ϱ ^ 4) (by positivity)
    (fun t _ => dp t) (fun t _ => ((dP t).const_mul c).fun_neg.congr_deriv (by ring))
    (fun t _ => (((dp t).fun_mul (dP t)).const_mul (2 * c ^ 2)).fun_neg.congr_deriv (by ring)) (fun t _ => by
      have b := pb t
      have b0 := sq_nonneg (p t)
      have e1 : |3 * p t ^ 2 - P| ≤ 2 * P := by rw [abs_le]; constructor <;> linarith
      have e2 : |(P - p t ^ 2) * (3 * p t ^ 2 - P)| ≤ P * (2 * P) := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ P - p t ^ 2)]
        exact mul_le_mul (by linarith) e1 (abs_nonneg _) P0
      have c3 : c ^ 3 ≤ 1 := pow_le_one₀ c0 c1
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 3)]
      have e3 := mul_le_mul (by linarith : 2 * c ^ 3 ≤ 2) e2 (abs_nonneg _) zero_le_two
      have e4 : P * P ≤ ϱ ^ 2 * ϱ ^ 2 := mul_le_mul Pb Pb P0 (by positivity)
      nlinarith)
  rw [abs_of_nonneg hh] at this
  have e0 : p 0 = ⟪y, (u : E)⟫ := by simp [hp, KK_zero]
  have e : p 0 + h * -(c * (P - p 0 ^ 2)) + h ^ 2 / 2 * -(2 * c ^ 2 * (p 0 * (P - p 0 ^ 2))) =
      ⟪y, (u : E)⟫ - h * c * (P - ⟪y, (u : E)⟫ ^ 2) - h ^ 2 * c ^ 2 * ⟪y, (u : E)⟫ * (P - ⟪y, (u : E)⟫ ^ 2) := by
    rw [e0]; ring
  rwa [e] at this

/-- One DKD step through second order. -/
theorem step_taylor {c h ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hϱ : 1 ≤ ϱ) {z : Phase E}
    (hz : ‖z.1‖ + h ≤ ϱ) : |(red (st (pull c) (DKD h) z)).1 - TR c h (red z).1 (red z).2| ≤ 7 * ϱ ^ 4 * h ^ 3 ∧
      |(red (st (pull c) (DKD h) z)).2 - Tq c h (red z).1 (red z).2| ≤ 7 * ϱ ^ 4 * h ^ 3 := by
  set y := mid h z with hy
  set u' := KK (h • pull c y) z.2 with hu
  have e0 : st (pull c) (DKD h) z = (y + (h / 2) • (u' : E), u') := rfl
  have yb : ‖y‖ ≤ ϱ := by
    have := norm_add_le z.1 ((h / 2) • (z.2 : E))
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (by linarith)
  have K := kick_taylor c0 c1 h0 y yb z.2
  obtain ⟨a1, a2⟩ := split_sq z.1 (h / 2) z.2
  obtain ⟨b1, b2⟩ := split_sq y (h / 2) u'
  have m1 : ‖y‖ ^ 2 - ⟪y, (z.2 : E)⟫ ^ 2 = (red z).1 - (red z).2 ^ 2 := mm_mid h z
  have q1 : ⟪y, (z.2 : E)⟫ = (red z).2 + h / 2 := a2
  have R1 : ‖y‖ ^ 2 = (red z).1 + h * (red z).2 + h ^ 2 / 4 := by
    have : ‖y‖ ^ 2 = ‖z.1‖ ^ 2 + 2 * (h / 2) * ⟪z.1, (z.2 : E)⟫ + (h / 2) ^ 2 := a1
    rw [this]; simp only [red]; ring
  have R2 : (red (st (pull c) (DKD h) z)).1 = ‖y‖ ^ 2 + h * ⟪y, (u' : E)⟫ + h ^ 2 / 4 := by
    rw [e0]; simp only [red]; rw [b1]; ring
  have q2 : (red (st (pull c) (DKD h) z)).2 = ⟪y, (u' : E)⟫ + h / 2 := by rw [e0]; exact b2
  rw [m1, q1] at K
  set m := (red z).1 - (red z).2 ^ 2 with hm
  set q := (red z).2 with hq
  set R := (red z).1 with hR
  have zb : ‖z.1‖ ≤ ϱ := by linarith
  have ϱ0 : 0 ≤ ϱ := by linarith
  have mb : 0 ≤ m ∧ m ≤ ϱ ^ 2 := by
    refine ⟨sub_nonneg.mpr (red_mem z), ?_⟩
    have : R ≤ ϱ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) zb 2
    linarith [sq_nonneg q]
  have qb : |q + h / 2| ≤ ϱ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ h / 2)]
    linarith [abs_q_le z]
  have c2 : c ^ 2 ≤ 1 := pow_le_one₀ c0 c1
  have h3 : 0 ≤ h ^ 3 := by positivity
  have ϱ1 : 1 ≤ ϱ ^ 2 := one_le_pow₀ hϱ
  set e := ⟪y, (u' : E)⟫ - (q + h / 2 - h * c * m - h ^ 2 * c ^ 2 * (q + h / 2) * m) with he
  constructor
  · have id : (red (st (pull c) (DKD h) z)).1 - TR c h R q = h * e - h ^ 3 * (c ^ 2 * ((q + h / 2) * m)) := by
      rw [R2, R1, TR, he]; ring
    rw [id]
    have t1 : |(q + h / 2) * m| ≤ ϱ * ϱ ^ 2 := by
      rw [abs_mul, abs_of_nonneg mb.1]; exact mul_le_mul qb mb.2 mb.1 ϱ0
    have t2 : |h ^ 3 * (c ^ 2 * ((q + h / 2) * m))| ≤ h ^ 3 * (1 * (ϱ * ϱ ^ 2)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg (sq_nonneg c)]
      gcongr
    have t3 : |h * e| ≤ 1 * (6 * ϱ ^ 4 * h ^ 3) := by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul h1 K (abs_nonneg _) zero_le_one
    refine (abs_sub _ _).trans ?_
    have t4 : ϱ * ϱ ^ 2 ≤ ϱ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hϱ (by positivity : 0 ≤ ϱ ^ 3)]
    nlinarith [mul_le_mul_of_nonneg_left t4 h3]
  · have id : (red (st (pull c) (DKD h) z)).2 - Tq c h R q = e - h ^ 3 * (c ^ 2 / 2 * m) := by
      rw [q2, Tq, he]; ring
    rw [id]
    have t2 : |h ^ 3 * (c ^ 2 / 2 * m)| ≤ h ^ 3 * (1 * ϱ ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg mb.1, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) mb.2 mb.1 zero_le_one) h3
    refine (abs_sub _ _).trans ?_
    have t4 : ϱ ^ 2 ≤ ϱ ^ 4 := pow_le_pow_right₀ hϱ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left t4 h3]

/-- The local error of one step in `(R, q)`. -/
theorem local_err {c h ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hϱ : 1 ≤ ϱ) {z : Phase E}
    (hz : ‖z.1‖ + h ≤ ϱ) : dist (red (st (pull c) (DKD h) z)) (red (flow (pull c) h z)) ≤ 15 * ϱ ^ 4 * h ^ 3 := by
  obtain ⟨a1, a2⟩ := step_taylor c0 c1 h0 h1 hϱ hz
  obtain ⟨b1, b2⟩ := flow_taylor c0 c1 h0 hϱ hz
  have p : 0 ≤ ϱ ^ 4 * h ^ 3 := by positivity
  rw [abs_sub_comm] at b1 b2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · exact (abs_sub_le _ (TR c h (red z).1 (red z).2) _).trans (by linarith)
  · exact (abs_sub_le _ (Tq c h (red z).1 (red z).2) _).trans (by linarith)

/-- After `k` steps the error in `(R, q)` is at most `k · 15 ϱ⁴ h³ e^{(2 + 2ϱ) k h}` when `|x₀| + (k + 1) h ≤ ϱ`. -/
theorem global_err {c h ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hϱ : 1 ≤ ϱ) (z : Phase E) (k : ℕ)
    (hz : ‖z.1‖ + (k + 1) * h ≤ ϱ) : dist (red ((st (pull c) (DKD h))^[k] z)) (red (flow (pull c) (k * h) z)) ≤
      k * (15 * ϱ ^ 4 * h ^ 3) * exp ((2 + 2 * ϱ) * (k * h)) := by
  induction k with
  | zero => simp [flow_zero (pull_lip c)]
  | succ k ih =>
    have hz' : ‖z.1‖ + (k + 1) * h + h ≤ ϱ := by push_cast at hz; linarith
    have ih := ih (by linarith)
    set w := (st (pull c) (DKD h))^[k] z with hw
    set w' := flow (pull c) (k * h) z with hw'
    have kh : 0 ≤ (k : ℝ) * h := by positivity
    have n1 : ‖w.1‖ + h ≤ ϱ := by
      have := iter_disp (F := pull c) (DKD 1) h0 z k
      rw [← DKD_scale] at this
      have d1 : darc (DKD 1) = 1 := by norm_num [darc, DKD]
      rw [d1, mul_one] at this
      linarith
    have n2 : ‖w'.1‖ + h ≤ ϱ := by
      have := norm_flow_le (pull_lip c) (k * h) z
      rw [abs_of_nonneg kh] at this
      linarith
    have e1 : (st (pull c) (DKD h))^[k + 1] z = st (pull c) (DKD h) w := Function.iterate_succ_apply' _ _ _
    have e2 : flow (pull c) ((k + 1 : ℕ) * h) z = flow (pull c) h w' := by
      rw [hw', ← flow_add (pull_lip c)]; congr 1; push_cast; ring
    rw [e1, e2]
    have a1 := local_err c0 c1 h0 h1 hϱ n1
    have a2 := stable c0 c1 h0 n1 n2
    refine (dist_triangle _ (red (flow (pull c) h w)) _).trans ?_
    have x1 : 1 ≤ exp ((2 + 2 * ϱ) * ((k + 1 : ℕ) * h)) := one_le_exp (by positivity)
    have x2 : exp ((2 + 2 * ϱ) * (k * h)) * exp ((2 + 2 * ϱ) * h) = exp ((2 + 2 * ϱ) * ((k + 1 : ℕ) * h)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have a3 : 0 ≤ 15 * ϱ ^ 4 * h ^ 3 := by positivity
    calc _ ≤ 15 * ϱ ^ 4 * h ^ 3 + k * (15 * ϱ ^ 4 * h ^ 3) * exp ((2 + 2 * ϱ) * (k * h)) * exp ((2 + 2 * ϱ) * h) := by
          refine add_le_add a1 (a2.trans ?_)
          exact mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = 15 * ϱ ^ 4 * h ^ 3 + k * (15 * ϱ ^ 4 * h ^ 3) * exp ((2 + 2 * ϱ) * ((k + 1 : ℕ) * h)) := by
          rw [mul_assoc _ (exp _), x2]
      _ ≤ 15 * ϱ ^ 4 * h ^ 3 * exp ((2 + 2 * ϱ) * ((k + 1 : ℕ) * h)) +
            k * (15 * ϱ ^ 4 * h ^ 3) * exp ((2 + 2 * ϱ) * ((k + 1 : ℕ) * h)) := by
          exact add_le_add (le_mul_of_one_le_right a3 x1) le_rfl
      _ = _ := by push_cast; ring

/-- The rate of `m = |x|² - (x·u)²`: after `K` steps of size `h = S/K ≤ 1` the error is at most `C h² e^{a |x₀|}`. -/
theorem rate {c S : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (S0 : 0 ≤ S) : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ K : ℕ, 0 < K → S ≤ K →
    ∀ z : Phase E, |mm ((st (pull c) (DKD (S / K)))^[K] z) - mm (flow (pull c) S z)| ≤
      C * exp (a * ‖z.1‖) * (S / K) ^ 2 := by
  refine ⟨S * (45 * 120) * exp ((1 + 2 * S) * (S + 1) + 2 * S), 1 + 2 * S, by positivity, by positivity,
    fun K hK hSK z => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  set h := S / K with hh
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one K0]; exact hSK
  have Kh : K * h = S := by rw [hh]; field_simp
  set ϱ := ‖z.1‖ + S + 1 with hϱ
  have ϱ1 : 1 ≤ ϱ := by rw [hϱ]; linarith [norm_nonneg z.1]
  have G := global_err c0 c1 h0 h1 ϱ1 z K (by rw [add_mul, Kh, one_mul]; linarith)
  rw [Kh] at G
  set w := (st (pull c) (DKD h))^[K] z with hw
  set w' := flow (pull c) S z with hw'
  have n1 : ‖w.1‖ ≤ ϱ := by
    have := iter_disp (F := pull c) (DKD 1) h0 z K
    rw [← DKD_scale] at this
    have d1 : darc (DKD 1) = 1 := by norm_num [darc, DKD]
    rw [d1, mul_one, Kh] at this
    linarith
  have n2 : ‖w'.1‖ ≤ ϱ := by
    have := norm_flow_le (pull_lip c) S z
    rw [abs_of_nonneg S0] at this
    linarith
  have d1 : |(red w).1 - (red w').1| ≤ dist (red w) (red w') := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have d2 : |(red w).2 - (red w').2| ≤ dist (red w) (red w') := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have s : |(red w).2 + (red w').2| ≤ 2 * ϱ :=
    (abs_add_le _ _).trans (by linarith [abs_q_le w, abs_q_le w'])
  have e : mm w - mm w' = ((red w).1 - (red w').1) - ((red w).2 + (red w').2) * ((red w).2 - (red w').2) := by
    simp only [mm, qq, red]; ring
  have b1 : |mm w - mm w'| ≤ 3 * ϱ * dist (red w) (red w') := by
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul s d2 (abs_nonneg _) (by positivity)
    nlinarith [dist_nonneg (x := red w) (y := red w')]
  -- `ϱ⁵ ≤ 120 e^ϱ`
  have b2 : ϱ ^ 5 ≤ 120 * exp ϱ := by
    have := Real.pow_div_factorial_le_exp ϱ (by linarith) 5
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this ⊢
    linarith
  calc |mm w - mm w'| ≤ 3 * ϱ * (K * (15 * ϱ ^ 4 * h ^ 3) * exp ((2 + 2 * ϱ) * S)) :=
        b1.trans (mul_le_mul_of_nonneg_left G (by positivity))
    _ = S * 45 * ϱ ^ 5 * exp ((2 + 2 * ϱ) * S) * h ^ 2 := by rw [← Kh]; ring
    _ ≤ S * 45 * (120 * exp ϱ) * exp ((2 + 2 * ϱ) * S) * h ^ 2 := by gcongr
    _ = _ := by
      have : exp ϱ * exp ((2 + 2 * ϱ) * S) =
          exp ((1 + 2 * S) * (S + 1) + 2 * S) * exp ((1 + 2 * S) * ‖z.1‖) := by
        rw [← exp_add, ← exp_add]; congr 1; rw [hϱ]; ring
      linear_combination S * 45 * 120 * h ^ 2 * this

end RTS.ShadowRate
