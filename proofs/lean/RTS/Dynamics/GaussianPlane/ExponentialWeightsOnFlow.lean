import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# Exponential weights along the Gaussian flow (paper: `res:clean-series`, resolvent bound)

`s = √(1 + R)` changes at speed at most one along a ray. The mean of `exp (λ (s_S - s_0))` over the refreshed
direction is at most `1 + O(S²)` for every start (`weight_mean`), and at most `1 - λ S²` far from the origin
(`weight_far`), with constants that do not depend on `S`.
-/

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.CleanSeriesPath

open Sampler FlowMap RadialChain

theorem le_of_deriv_nonneg {S : ℝ} {f f' : ℝ → ℝ} (h : ∀ t ∈ Icc 0 S, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Icc 0 S, 0 ≤ f' t) :
    ∀ t ∈ Icc 0 S, f 0 ≤ f t := fun t ht => by
  have m : MonotoneOn f (Icc 0 S) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by rw [(h t (interior_subset ht)).deriv]; exact h0 t (interior_subset ht)
  exact m ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- Two derivatives: `f'' ≤ g''` with equal value and slope at `0` gives `f ≤ g`. -/
theorem le_of_second {S : ℝ} (hS : 0 ≤ S) {f f1 f2 g g1 g2 : ℝ → ℝ} (hf : ∀ t ∈ Icc 0 S, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t ∈ Icc 0 S, HasDerivAt f1 (f2 t) t) (hg : ∀ t ∈ Icc 0 S, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t ∈ Icc 0 S, HasDerivAt g1 (g2 t) t) (h0 : f 0 = g 0) (h1 : f1 0 = g1 0) (h2 : ∀ t ∈ Icc 0 S, f2 t ≤ g2 t) :
    f S ≤ g S := by
  have a := le_of_deriv_nonneg (f := fun t => g1 t - f1 t) (fun t ht => (hg1 t ht).sub (hf1 t ht))
    fun t ht => sub_nonneg.mpr (h2 t ht)
  have b := le_of_deriv_nonneg (f := fun t => g t - f t) (fun t ht => (hg t ht).sub (hf t ht))
    (fun t ht => by have := a t ht; simp only [h1, sub_self] at this; exact this) S ⟨hS, le_rfl⟩
  simp only [h0, sub_self] at b
  linarith

theorem exp_lower {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / (2 * (1 + y)) ≤ exp (-y) - 1 + y := by
  rw [div_le_iff₀ (by positivity)]
  have h := le_of_deriv_nonneg (S := y) (f := fun t => (exp (-t) - 1 + t) * (2 * (1 + t)) - t ^ 2)
    (f' := fun t => 2 * t * (1 - exp (-t))) (fun t _ => by
      have e : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by simpa using (hasDerivAt_id t).fun_neg.exp
      have i := hasDerivAt_id t
      refine (((e.sub_const 1).fun_add i).fun_mul ((i.const_add 1).const_mul 2)).fun_sub (i.fun_pow 2) |>.congr_deriv ?_
      simp only [id]; norm_num; ring) (fun t ht => by
      have : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith [ht.1])
      have := ht.1
      exact mul_nonneg (by linarith) (by linarith)) y ⟨hy, le_rfl⟩
  norm_num at h
  linarith

/-! ### One path -/

section path

variable {c : ℝ} {R q : ℝ → ℝ} (hR : ∀ t, HasDerivAt R (2 * q t) t) (hq : ∀ t, HasDerivAt q (1 - c * (R t - q t ^ 2)) t)
  (hm : ∀ t, q t ^ 2 ≤ R t)
include hR hm

theorem s_pos (t : ℝ) : 1 ≤ √(1 + R t) := by
  rw [Real.one_le_sqrt]; linarith [(sq_nonneg _).trans (hm t)]

theorem s_deriv (t : ℝ) : HasDerivAt (fun t => √(1 + R t)) (q t / √(1 + R t)) t := by
  have h : 1 + R t ≠ 0 := by have := (sq_nonneg _).trans (hm t); positivity
  refine (((hR t).const_add 1).sqrt h).congr_deriv ?_
  ring

omit hR in
theorem slope_le (t : ℝ) : |q t / √(1 + R t)| ≤ 1 := by
  have R0 := (sq_nonneg _).trans (hm t)
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (by positivity)]
  exact Real.abs_le_sqrt (by linarith [hm t])

theorem s_lip {t : ℝ} (ht : 0 ≤ t) : |√(1 + R t) - √(1 + R 0)| ≤ t := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => √(1 + R t)) (C := 1) (s := Icc 0 t)
    (fun r _ => (s_deriv hR hm r).hasDerivWithinAt) (fun r _ => slope_le hm r) (convex_Icc _ _)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [abs_of_nonneg ht] using this

include hq

theorem m_const (t : ℝ) : R t - q t ^ 2 = (R 0 - q 0 ^ 2) * exp (c * (R t - R 0)) := by
  have hd : ∀ t, HasDerivAt (fun t => (R t - q t ^ 2) * exp (-(c * R t))) 0 t := fun t => by
    refine (((hR t).fun_sub ((hq t).fun_pow 2)).fun_mul ((hR t).const_mul c).fun_neg.exp).congr_deriv ?_
    norm_num; ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have e : exp (c * (R t - R 0)) = exp (-(c * R 0)) * exp (c * R t) := by rw [← exp_add]; congr 1; ring
  rw [e, ← mul_assoc, ← h, mul_assoc, ← exp_add]; simp

/-- The impact parameter decays at most at the rate `2 c s₀`. -/
theorem m_lower (c0 : 0 ≤ c) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (R 0 - q 0 ^ 2) * exp (-(2 * c * √(1 + R 0) * t)) ≤ R t - q t ^ 2 := by
  rw [m_const hR hq hm t]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by linarith [hm 0])
  have a := s_pos hR hm 0
  have b := (abs_le.mp (s_lip hR hm t0)).1
  have e0 := Real.sq_sqrt (show 0 ≤ 1 + R 0 by linarith [(sq_nonneg _).trans (hm 0)])
  have e1 := Real.sq_sqrt (show 0 ≤ 1 + R t by linarith [(sq_nonneg _).trans (hm t)])
  have : (√(1 + R 0) - t) ^ 2 ≤ √(1 + R t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have k : -(2 * √(1 + R 0) * t) ≤ R t - R 0 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left k c0]

/-- The exponential weight along one path. -/
theorem weight_path (c0 : 0 < c) {lam S : ℝ} (l0 : 0 ≤ lam) (S0 : 0 ≤ S) (S1 : S ≤ 1) :
    exp (lam * (√(1 + R S) - √(1 + R 0))) ≤ 1 + lam * (q 0 / √(1 + R 0)) * S + (lam + lam ^ 2) * exp (lam * S) * S ^ 2 / 2 -
      lam * c * exp (-(lam * S)) * (R 0 - q 0 ^ 2) / (√(1 + R 0) + S) * (S ^ 2 / (2 * (1 + 2 * c * √(1 + R 0) * S))) := by
  set s : ℝ → ℝ := fun t => √(1 + R t) with hs
  have sp : ∀ t, 1 ≤ s t := s_pos hR hm
  have sd : ∀ t, HasDerivAt s (q t / s t) t := s_deriv hR hm
  have sq2 : ∀ t, s t ^ 2 = 1 + R t := fun t => Real.sq_sqrt (by linarith [(sq_nonneg _).trans (hm t)])
  set θ := 2 * c * s 0 with hθ
  have θ0 : 0 < θ := by have := sp 0; positivity
  set K := (lam + lam ^ 2) * exp (lam * S) with hK
  set k := lam * c * exp (-(lam * S)) * (R 0 - q 0 ^ 2) / (s 0 + S) with hk
  have m0 : 0 ≤ R 0 - q 0 ^ 2 := by linarith [hm 0]
  have k0 : 0 ≤ k := by have := sp 0; positivity
  set g : ℝ → ℝ := fun t => exp (lam * (s t - s 0)) with hg
  have dg : ∀ t, HasDerivAt g (lam * (q t / s t) * g t) t := fun t => by
    refine (((sd t).sub_const (s 0)).const_mul lam).exp.congr_deriv ?_
    simp only [hg]; ring
  have dg1 : ∀ t, HasDerivAt (fun t => lam * (q t / s t) * g t)
      ((lam * ((1 - c * (R t - q t ^ 2)) / s t - q t ^ 2 / s t ^ 3) + lam ^ 2 * (q t / s t) ^ 2) * g t) t := fun t => by
    have n0 : s t ≠ 0 := by have := sp t; positivity
    refine ((((hq t).fun_div (sd t) n0).const_mul lam).fun_mul (dg t)).congr_deriv ?_
    field_simp
  have dG : ∀ t, HasDerivAt (fun t => 1 + lam * (q 0 / s 0) * t + K * t ^ 2 / 2 - k * (exp (-(θ * t)) - 1 + θ * t) / θ ^ 2)
      (lam * (q 0 / s 0) + K * t - k * (1 - exp (-(θ * t))) / θ) t := fun t => by
    have i := hasDerivAt_id t
    have e : HasDerivAt (fun t : ℝ => exp (-(θ * t))) (-(θ * exp (-(θ * t)))) t := by
      refine (i.const_mul θ).fun_neg.exp.congr_deriv ?_
      simp only [id]; ring
    refine ((((i.const_mul _).const_add 1).fun_add (((i.fun_pow 2).const_mul K).div_const 2)).fun_sub
      ((((e.sub_const 1).fun_add (i.const_mul θ)).const_mul k).div_const (θ ^ 2))).congr_deriv ?_
    simp only [id]; field_simp; norm_num; ring
  have dG1 : ∀ t, HasDerivAt (fun t => lam * (q 0 / s 0) + K * t - k * (1 - exp (-(θ * t))) / θ)
      (K - k * exp (-(θ * t))) t := fun t => by
    have i := hasDerivAt_id t
    have e : HasDerivAt (fun t : ℝ => exp (-(θ * t))) (-(θ * exp (-(θ * t)))) t := by
      refine (i.const_mul θ).fun_neg.exp.congr_deriv ?_
      simp only [id]; ring
    refine (((i.const_mul K).const_add _).fun_sub (((e.const_sub 1).const_mul k).div_const θ)).congr_deriv ?_
    field_simp
  have key := le_of_second S0 (fun t _ => dg t) (fun t _ => dg1 t) (fun t _ => dG t) (fun t _ => dG1 t)
    (by simp [hg]) (by simp [hg]) fun t ht => ?_
  · refine key.trans ?_
    have h1 := exp_lower (y := θ * S) (by positivity)
    have h2 : S ^ 2 / (2 * (1 + θ * S)) ≤ (exp (-(θ * S)) - 1 + θ * S) / θ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h1
      ring
    have h3 := mul_le_mul_of_nonneg_left h2 k0
    have e0 : √(1 + R 0) = s 0 := rfl
    have e1 : k * (exp (-(θ * S)) - 1 + θ * S) / θ ^ 2 = k * ((exp (-(θ * S)) - 1 + θ * S) / θ ^ 2) := mul_div_assoc _ _ _
    simp only [e0, ← hθ, e1]
    linarith
  · have a1 := (abs_le.mp (s_lip hR hm ht.1))
    have g1 : g t ≤ exp (lam * S) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (a1.2.trans ht.2) l0)
    have g2 : exp (-(lam * S)) ≤ g t := by
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (show -S ≤ s t - s 0 by linarith [a1.1, ht.2]) l0
      linarith
    have gp : 0 < g t := exp_pos _
    have b1 : (q t / s t) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (slope_le hm t)
    have st := sp t
    have b2 : 1 / s t ≤ 1 := by rw [div_le_one (by linarith)]; exact st
    have b3 : 0 ≤ q t ^ 2 / s t ^ 3 := by positivity
    have mt := m_lower hR hq hm c0.le ht.1 (ht.2.trans S1)
    have b4 : (R 0 - q 0 ^ 2) * exp (-(θ * t)) / (s 0 + S) ≤ (R t - q t ^ 2) / s t :=
      div_le_div₀ (by linarith [hm t]) mt (by linarith) (by linarith [a1.2, ht.2])
    have b5 : 0 ≤ (R 0 - q 0 ^ 2) * exp (-(θ * t)) / (s 0 + S) := by have := sp 0; positivity
    calc (lam * ((1 - c * (R t - q t ^ 2)) / s t - q t ^ 2 / s t ^ 3) + lam ^ 2 * (q t / s t) ^ 2) * g t
        ≤ ((lam + lam ^ 2) - lam * c * ((R t - q t ^ 2) / s t)) * g t := by
          refine mul_le_mul_of_nonneg_right ?_ gp.le
          have e : (1 - c * (R t - q t ^ 2)) / s t = 1 / s t - c * ((R t - q t ^ 2) / s t) := by ring
          rw [e]
          nlinarith [mul_le_mul_of_nonneg_left b1 (sq_nonneg lam), mul_le_mul_of_nonneg_left b2 l0,
            mul_nonneg l0 b3]
      _ = (lam + lam ^ 2) * g t - lam * c * ((R t - q t ^ 2) / s t) * g t := by ring
      _ ≤ K - lam * c * ((R 0 - q 0 ^ 2) * exp (-(θ * t)) / (s 0 + S)) * exp (-(lam * S)) := by
          refine sub_le_sub (mul_le_mul_of_nonneg_left g1 (by positivity)) ?_
          refine mul_le_mul (mul_le_mul_of_nonneg_left b4 (by positivity)) g2 (exp_pos _).le ?_
          exact mul_nonneg (by positivity) (b5.trans b4)
      _ = K - k * exp (-(θ * t)) := by rw [hk]; ring

end path

/-! ### The mean over the refreshed direction -/

section mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The smooth radius of the end of a trajectory from `(x, u)`. -/
noncomputable def sE (x : E) : ℝ := √(1 + ‖x‖ ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sE_cont : Continuous (sE : E → ℝ) := by unfold sE; fun_prop

/-- The end point of the trajectory of length `S` from `(x, u)`. -/
noncomputable def pt (c S : ℝ) (x : E) (u : Dir E) : E := (flow (pull c) S (x, u)).1

omit [MeasurableSpace E] [BorelSpace E] in
theorem pt_cont (c S : ℝ) (x : E) : Continuous fun u : Dir E => pt c S x u :=
  continuous_fst.comp ((continuous_flow_right (pull_lip c) S).comp (by fun_prop))

omit [MeasurableSpace E] [BorelSpace E] in
theorem weight_one {c : ℝ} (c0 : 0 < c) {lam S : ℝ} (l0 : 0 ≤ lam) (S0 : 0 ≤ S) (S1 : S ≤ 1) (x : E) (u : Dir E) :
    exp (lam * (sE (pt c S x u) - sE x)) ≤ 1 + lam * S / sE x * ⟪(u : E), x⟫ + (lam + lam ^ 2) * exp (lam * S) * S ^ 2 / 2 -
      lam * c * exp (-(lam * S)) / (sE x + S) * (S ^ 2 / (2 * (1 + 2 * c * sE x * S))) * (‖x‖ ^ 2 - ⟪(u : E), x⟫ ^ 2) := by
  have r := radialRay (isRay_flow (pull_lip (E := E) c) (x, u))
  have z0 : flow (pull c) 0 (x, u) = (x, u) := flow_zero (pull_lip c) _
  have h := weight_path (c := c) (R := fun t => ‖(flow (pull c) t (x, u)).1‖ ^ 2)
    (q := fun t => ⟪(flow (pull c) t (x, u)).1, ((flow (pull c) t (x, u)).2 : E)⟫) r.hasDerivAt_R
    (fun t => (r.hasDerivAt_q t).congr_deriv (by ring)) (fun t => red_mem (flow (pull c) t (x, u))) c0 l0 S0 S1
  simp only [z0] at h
  refine h.trans (le_of_eq ?_)
  rw [real_inner_comm x (u : E)]
  simp only [sE]
  ring

variable [Nontrivial E]

theorem mean_inner (x : E) : ∫ u : Dir E, ⟪(u : E), x⟫ ∂unif E = 0 := by
  have h := (unif_neg (E := E)).integral_comp' (f := MeasurableEquiv.neg (Dir E)) (fun u : Dir E => ⟪(u : E), x⟫)
  have e : ∀ u : Dir E, ⟪((MeasurableEquiv.neg (Dir E) u : Dir E) : E), x⟫ = -⟪(u : E), x⟫ := fun u => inner_neg_left _ _
  simp only [e] at h
  rw [integral_neg] at h
  linarith

/-- The mean of the exponential weight. -/
theorem weight_mean {c : ℝ} (c0 : 0 < c) {lam S : ℝ} (l0 : 0 ≤ lam) (S0 : 0 ≤ S) (S1 : S ≤ 1) (x : E) :
    ∫ u : Dir E, exp (lam * (sE (pt c S x u) - sE x)) ∂unif E ≤ 1 + (lam + lam ^ 2) * exp (lam * S) * S ^ 2 / 2 -
      lam * c * exp (-(lam * S)) / (sE x + S) * (S ^ 2 / (2 * (1 + 2 * c * sE x * S))) *
        (‖x‖ ^ 2 * (1 - 1 / Module.finrank ℝ E)) := by
  have i0 : Integrable (fun u : Dir E => exp (lam * (sE (pt c S x u) - sE x))) (unif E) := by
    refine SphereMoments.integrable_dir ?_
    have := (sE_cont (E := E)).comp (pt_cont c S x)
    simp only [Function.comp_def] at this
    fun_prop
  have i1 : Integrable (fun u : Dir E => ⟪(u : E), x⟫) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have i2 : Integrable (fun u : Dir E => ⟪(u : E), x⟫ ^ 2) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  set A := lam * S / sE x
  set B := (lam + lam ^ 2) * exp (lam * S) * S ^ 2 / 2
  set C := lam * c * exp (-(lam * S)) / (sE x + S) * (S ^ 2 / (2 * (1 + 2 * c * sE x * S)))
  have i3 : Integrable (fun u : Dir E => A * ⟪(u : E), x⟫ + C * ⟪(u : E), x⟫ ^ 2) (unif E) :=
      (i1.const_mul A).add (i2.const_mul C)
  have h := integral_mono i0 (g := fun u : Dir E => (1 + B - C * ‖x‖ ^ 2) + (A * ⟪(u : E), x⟫ + C * ⟪(u : E), x⟫ ^ 2))
    ((integrable_const _).add i3) fun u => by
      refine (weight_one c0 l0 S0 S1 x u).trans (le_of_eq ?_)
      simp only [A, B, C]; ring
  refine h.trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) i3,
    integral_add (i1.const_mul A) (i2.const_mul C), integral_const_mul, integral_const_mul, mean_inner,
    SphereMoments.second]
  simp
  ring

/-- **Drift far from the origin**: the weight contracts by `1 - λ S²` at distance at least `32 D`, for every `S ≤ 1/(64 D)`. -/
theorem weight_far {c : ℝ} (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E) {lam S : ℝ}
    (l0 : 0 ≤ lam) (l1 : lam ≤ 1) (S0 : 0 ≤ S) (S1 : S ≤ 1 / (64 * Module.finrank ℝ E)) {x : E}
    (hx : 32 * (Module.finrank ℝ E : ℝ) ≤ ‖x‖) :
    ∫ u : Dir E, exp (lam * (sE (pt c S x u) - sE x)) ∂unif E ≤ 1 - lam * S ^ 2 := by
  set D : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hDr
  have D2 : (2 : ℝ) ≤ D := by rw [hDr]; exact_mod_cast hD
  have cp : c = 1 / (D - 1) := by rw [eq_div_iff (by linarith)]; exact hc
  have c0 : 0 < c := by rw [cp]; exact div_pos one_pos (by linarith)
  have c1 : c ≤ 1 := by rw [cp, div_le_one (by linarith)]; linarith
  have S2 : S ≤ 1 / 128 := S1.trans (by gcongr; linarith)
  have hSD : 64 * D * S ≤ 1 := by rw [le_div_iff₀ (by positivity)] at S1; linarith
  have h := weight_mean c0 l0 S0 (by linarith) x
  refine h.trans ?_
  have s1 : ‖x‖ ≤ sE x := by
    unfold sE; exact Real.le_sqrt_of_sq_le (by linarith)
  have s2 : sE x ≤ ‖x‖ + 1 := by
    unfold sE; rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg x]
  have r1 : 64 ≤ ‖x‖ := by linarith
  have ls : lam * S ≤ 1 / 128 := by nlinarith
  have ls0 : 0 ≤ lam * S := mul_nonneg l0 S0
  have e1 : exp (lam * S) ≤ 1.01 := by
    have := Real.exp_bound_div_one_sub_of_interval ls0 (by linarith)
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have e2 : 0.99 ≤ exp (-(lam * S)) := by linarith [Real.add_one_le_exp (-(lam * S))]
  -- the gain
  have g1 : 8 * D * ((sE x + S) * (2 * (1 + 2 * c * sE x * S))) ≤ 2 * ‖x‖ ^ 2 := by
    have a1 : sE x + S ≤ 1.02 * ‖x‖ := by linarith
    have a2 : 2 * (1 + 2 * c * sE x * S) ≤ 2 * (1 + 2.04 * ‖x‖ * S) := by
      have : c * (sE x * S) ≤ 1 * ((1.02 * ‖x‖) * S) :=
        mul_le_mul c1 (mul_le_mul_of_nonneg_right (by linarith) S0) (mul_nonneg (by linarith) S0) zero_le_one
      nlinarith
    have a0 : 0 ≤ sE x + S := by linarith [norm_nonneg x]
    have a3 : 0 ≤ 1 + 2.04 * ‖x‖ * S := by positivity
    have a4 : (sE x + S) * (2 * (1 + 2 * c * sE x * S)) ≤ (1.02 * ‖x‖) * (2 * (1 + 2.04 * ‖x‖ * S)) :=
      mul_le_mul a1 a2 (by have : 0 ≤ sE x := by linarith
                           positivity) (by positivity)
    have a5 : 8 * D * (1.02 * 2 * (1 + 2.04 * ‖x‖ * S)) ≤ 2 * ‖x‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hSD (norm_nonneg x)]
    nlinarith [mul_le_mul_of_nonneg_right a5 (norm_nonneg x)]
  have sp : 0 < sE x + S := by linarith
  have tp : 0 < 2 * (1 + 2 * c * sE x * S) := by have : 0 ≤ sE x := by linarith
                                                 positivity
  have g2 : lam * c * exp (-(lam * S)) / (sE x + S) * (S ^ 2 / (2 * (1 + 2 * c * sE x * S))) * (‖x‖ ^ 2 * (1 - 1 / D)) =
      lam * S ^ 2 * exp (-(lam * S)) * (‖x‖ ^ 2 / (D * ((sE x + S) * (2 * (1 + 2 * c * sE x * S))))) := by
    have : c * (1 - 1 / D) = 1 / D := by
      rw [cp]; field_simp [show D - 1 ≠ 0 by linarith]
    calc _ = lam * S ^ 2 * exp (-(lam * S)) * (‖x‖ ^ 2 * (c * (1 - 1 / D)) / ((sE x + S) * (2 * (1 + 2 * c * sE x * S)))) := by
          field_simp
      _ = _ := by rw [this]; field_simp
  have g3 : 4 ≤ ‖x‖ ^ 2 / (D * ((sE x + S) * (2 * (1 + 2 * c * sE x * S)))) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [g2]
  have l2 : 0 ≤ lam * S ^ 2 := by positivity
  have g4 : lam * S ^ 2 * (0.99 * 4) ≤ lam * S ^ 2 * exp (-(lam * S)) *
      (‖x‖ ^ 2 / (D * ((sE x + S) * (2 * (1 + 2 * c * sE x * S))))) := by
    rw [mul_assoc (lam * S ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul e2 g3 (by norm_num) (exp_pos _).le) l2
  have g5 : (lam + lam ^ 2) * exp (lam * S) * S ^ 2 / 2 ≤ lam * S ^ 2 * 1.01 := by
    have : (1 + lam) * exp (lam * S) / 2 ≤ 1.01 := by nlinarith [exp_pos (lam * S)]
    calc _ = lam * S ^ 2 * ((1 + lam) * exp (lam * S) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this l2
  linarith

end mean

end RTS.CleanSeriesPath
