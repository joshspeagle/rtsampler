import RTS.LargeData.GaussianRates.ForcingConstants

/-!
# The second moments of a chain that is close to the reference chain (paper: `prop:near-gauss`)

`Rm_le` bounds the additional term in the recursion of the second moments. The mean forcing by the changed damping is treated by the corrector
(`GsrCorr.corr`) and the rest by the Cauchy-Schwarz inequality. `near` combines it with the loss of the comparable form (`GsrLoss.closed`): the second moments
of every stationary law differ from those of the reference chain by at most `2.3 A₀ η` times the comparison form, and `η` is the explicit function `et` of
the sizes of the changes.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrClose

open RateEnergy RateKernel ChainStep RandomStep NoiseLimit DampCov DampLimit GsrForm GsrPair GsrCore GsrLoss GsrStat GsrDef GsrCorr GsrSize GsrNear

/-- The sum of the five terms. -/
theorem sum_le {I1 I2 I3 I4 I5 t G n a δ d h ε g L S4 y r F ℓ : ℝ} (t1 : 1 ≤ t) (G0 : 0 ≤ G) (n0 : 0 ≤ n) (a0 : 0 < a) (δ0 : 0 ≤ δ) (d0 : 0 ≤ d) (h0 : 0 ≤ h)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (g0 : 0 ≤ g) (L0 : 0 ≤ L) (S0 : 0 ≤ S4) (y0 : 0 ≤ y) (r0 : 0 ≤ r) (F0 : 0 ≤ F) (hF : 2.5 * δ * d ≤ F) (er : n ≤ r)
    (r2 : r ^ 2 = ℓ / a)
    (i1 : |I1| ≤ n / a * (1.04 * (t * G) * δ * (δ * (1.42 * (t * d))) + h * (1.04 * (t * G)) * δ * ((1 + ε) * (1.04 * (t * g * d))) +
      1.6 * h * (1.42 * (t * g * G)) * δ * (1.42 * (t * d)) + 1.6 * h * (1.04 * (t * G)) * L * (t * S4)))
    (i2 : |I2| ≤ 1.42 * (t * n) * (n * (δ * (1.42 * (t * d))))) (i3 : |I3| ≤ t * G * (n * ε * (1.04 * (t * g * d))))
    (i4 : |I4| ≤ 2 * (t * y * r) * (n * (t * F))) (p5 : 0 ≤ I5) (i5 : I5 ≤ (n * (t * F)) ^ 2) :
    |2 * (I1 + I2 + h * I3 + I4) + I5| ≤ t ^ 2 * ((2.1 * h * ε * (g * d) + 2 / a * (1.5 * δ ^ 2 * d + 5.5 * h * δ * (g * d) + 1.7 * h * L * S4)) * (G * n) +
      F * (2 + 4 * y + F) / a * ℓ) := by
  have t0 : 0 ≤ t := by linarith
  have w1 : |2 * (I1 + I2 + h * I3 + I4) + I5| ≤ 2 * |I1| + 2 * |I2| + 2 * (h * |I3|) + 2 * |I4| + I5 := by
    have x1 := abs_le.mp (le_refl |I1|)
    have x2 := abs_le.mp (le_refl |I2|)
    have x3 := abs_le.mp (le_refl |I3|)
    have x4 := abs_le.mp (le_refl |I4|)
    have x5 := mul_le_mul_of_nonneg_left x3.1 h0
    have x6 := mul_le_mul_of_nonneg_left x3.2 h0
    rw [abs_le]; constructor <;> linarith [x1.1, x1.2, x2.1, x2.2, x4.1, x4.2]
  have j1 : |I1| ≤ t ^ 2 * (1 / a * (1.5 * δ ^ 2 * d + 5.5 * h * δ * (g * d) + 1.7 * h * L * S4) * (G * n)) := by
    refine i1.trans ?_
    calc _ ≤ n / a * (t ^ 2 * G * (1.5 * δ ^ 2 * d + 5.5 * h * δ * (g * d) + 1.7 * h * L * S4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have x1 : 0 ≤ t ^ 2 * G * δ ^ 2 * d := by positivity
          have x2 : 0 ≤ h * (t ^ 2 * G) * δ * (g * d) := by positivity
          have x5 : 0 ≤ t ^ 2 * (G * h * L * S4) := by positivity
          have x6 := mul_le_mul_of_nonneg_right ε1 x2
          calc _ = 1.4768 * (t ^ 2 * G * δ ^ 2 * d) + 1.0816 * (h * (t ^ 2 * G) * δ * (g * d)) + 1.0816 * (ε * (h * (t ^ 2 * G) * δ * (g * d))) +
                3.22624 * (h * (t ^ 2 * G) * δ * (g * d)) + 1.664 * (t ^ 2 * (G * h * L * S4)) := by ring
            _ ≤ 1.5 * (t ^ 2 * G * δ ^ 2 * d) + 5.5 * (h * (t ^ 2 * G) * δ * (g * d)) + 1.7 * (t ^ 2 * (G * h * L * S4)) := by linarith
            _ = _ := by ring
      _ = _ := by ring
  have e2 : n ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ n0 er 2
  have j2 : 2 * |I2| ≤ t ^ 2 * (2 * F * r ^ 2) := by
    calc 2 * |I2| ≤ 2 * (1.42 * (t * n) * (n * (δ * (1.42 * (t * d))))) := by gcongr
      _ = 1.61312 * (t ^ 2 * (2.5 * δ * d) * n ^ 2) := by ring
      _ ≤ 1.61312 * (t ^ 2 * F * r ^ 2) := by gcongr
      _ ≤ _ := by have : 0 ≤ t ^ 2 * F * r ^ 2 := by positivity
                  linarith
  have j3 : 2 * (h * |I3|) ≤ t ^ 2 * (2.1 * h * ε * (g * d) * (G * n)) := by
    calc _ ≤ 2 * (h * (t * G * (n * ε * (1.04 * (t * g * d))))) := by gcongr
      _ = 2.08 * (t ^ 2 * (h * ε * (g * d) * (G * n))) := by ring
      _ ≤ _ := by have : 0 ≤ t ^ 2 * (h * ε * (g * d) * (G * n)) := by positivity
                  linarith
  have j4 : 2 * |I4| ≤ t ^ 2 * (4 * y * F * r ^ 2) := by
    calc _ ≤ 2 * (2 * (t * y * r) * (n * (t * F))) := by gcongr
      _ ≤ 2 * (2 * (t * y * r) * (r * (t * F))) := by gcongr
      _ = _ := by ring
  have j5 : I5 ≤ t ^ 2 * (F ^ 2 * r ^ 2) := by
    refine i5.trans ?_
    calc (n * (t * F)) ^ 2 = t ^ 2 * (F ^ 2 * n ^ 2) := by ring
      _ ≤ _ := by gcongr
  have fin : F * (2 + 4 * y + F) / a * ℓ = 2 * F * r ^ 2 + 4 * y * F * r ^ 2 + F ^ 2 * r ^ 2 := by rw [r2]; ring
  rw [fin]
  refine w1.trans (le_trans (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left j1 zero_le_two) j2) j3) j4) j5) (le_of_eq ?_))
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]
variable {p : B → ℝ} {A H J V : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ q α l δ L ε θ Λ a zb S4 t : ℝ}

variable (D : Dat p (fun b => K b m) A H J V h c σ q α l) (N : Near p H s n K m h δ L ε θ) (hν : ∀ b, ν.real {b} = p b)
  (f2 : Fin2 m μ) (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ)
  (q2 : q ≤ 2) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (Λ0 : 0 ≤ Λ) (α1 : α ≤ 1) (hc : 1 / 2 ≤ c) (ε1 : ε ≤ 1)
  (a0 : 0 < a) (a1 : a ≤ 1) (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - A e, e⟫)
  (mar : ∀ e, chi p (fun b => K b m) A e / (1 - q / 4) ≤ ⟪e - A e, e⟫)
  (hz : ∀ e, ∑ b, p b * (h * ⟪e, n b m⟫) ^ 2 ≤ zb * ‖e‖ ^ 2) (az : a ≤ zb)
  (S0 : 0 ≤ S4) (h4 : ∫⁻ w, ENNReal.ofReal (‖w.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal ((t * S4) ^ 2))

include D N hν f2 inv in
omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
/-- The part of the additional term that contains the mean step. -/
theorem lin_part [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (z : E × E) :
    ∫ o : (E × E) × (B × E), lin m (T H h c A z) o.1 * ⟪ee h c z, fo H s n K m h o.1 o.2.1⟫ ∂PP μ ν =
      ∫ w, ⟪(T H h c A z).1, mid h w - m⟫ * ⟪ee h c z, Rb p K m (mid h w) w.2⟫ ∂μ + ∫ w, ⟪A (ee h c z), w.2⟫ * ⟪ee h c z, Rb p K m (mid h w) w.2⟫ ∂μ +
        h * ∫ w, lin m (T H h c A z) w * ⟪ee h c z, s (mid h w) + H (mid h w - m)⟫ ∂μ := by
  have S := D.st
  have lf := l2_fo N S f2 inv z
  have lL : MemLp (fun o : (E × E) × (B × E) => lin m (T H h c A z) o.1) 2 (PP μ ν) := l2_0 f2 _
  rw [bat hν (G := fun w b => lin m (T H h c A z) w * ⟪ee h c z, fo H s n K m h w b⟫) (mulI lL lf)]
  obtain ⟨lv, lg, lH⟩ := l2_norms N S f2
  obtain ⟨-, ⟨lR, -⟩, -, -⟩ := l2_vecs N S f2
  have cR := Rb_cont N
  have cs := N.cs
  have m1 : Measurable fun w : E × E => ⟪ee h c z, Rb p K m (mid h w) w.2⟫ := by
    have : Continuous fun w : E × E => ⟪ee h c z, Rb p K m (mid h w) w.2⟫ := by unfold mid; fun_prop
    exact this.measurable
  have m2 : Measurable fun w : E × E => ⟪ee h c z, s (mid h w) + H (mid h w - m)⟫ := by
    have : Continuous fun w : E × E => ⟪ee h c z, s (mid h w) + H (mid h w - m)⟫ := by unfold mid; fun_prop
    exact this.measurable
  have r1 := (dom (C := ‖ee h c z‖) m1 lR fun w => abs_real_inner_le_norm _ _).1
  have r2 := (dom (C := ‖ee h c z‖ * ε) m2 lH fun w => (abs_real_inner_le_norm _ _).trans (by
    have := mul_le_mul_of_nonneg_left (N.score (mid h w)) (norm_nonneg (ee h c z)); linarith)).1
  have l2 : MemLp (fun w : E × E => ⟪A (ee h c z), w.2⟫) 2 μ := (dom (C := ‖A (ee h c z)‖) (by fun_prop) lv fun w => abs_real_inner_le_norm _ _).1
  rw [← integral_const_mul, ← RateEss.int3 (mulI (lg _) r1) (mulI l2 r1) ((mulI (f2.2 _) r2).const_mul h)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have k1 : ∑ b, p b * (lin m (T H h c A z) w * ⟪ee h c z, fo H s n K m h w b⟫) = lin m (T H h c A z) w * ⟪ee h c z, ∑ b, p b • fo H s n K m h w b⟫ := by
    rw [inner_sum, mul_sum]; exact sum_congr rfl fun b _ => by rw [inner_smul_right]; ring
  simp only [k1]
  rw [fo_mean N S.p1, inner_add_right, inner_smul_right]
  have := lin_T (m := m) (h := h) (c := c) (H := H) (A := A) z w
  rw [mul_add]
  nth_rewrite 1 [this]
  ring

include D α1 in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem A_le (e : E) : ‖A e‖ ≤ ‖e‖ := by
  have := RateGeneral.norm_le_form (q := 1) D.st.sA (fun x => by
      have := D.Aα x
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at this
      nlinarith [sq_nonneg ‖x‖]) (fun x => by
      have := D.A1 x
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at this
      linarith) zero_le_one e
  rwa [one_mul] at this

set_option maxHeartbeats 1600000 in
include D N hν f2 inv q2 hΛ Λ0 α1 hc ε1 a0 a1 hA mar hz az S0 h4 in
/-- **The additional term is small.** -/
theorem Rm_le (t1 : 1 ≤ t) (hk : ∀ z, ∫ w, lin m z w ^ 2 ∂μ ≤ t ^ 2 * Gs J V z) (z : E × E) : |Rm μ ν H s n K m h c z| ≤
    t ^ 2 * (C1 δ L ε h Λ (Module.finrank ℝ E) a S4 * (√(Gs J V z) * ‖ee h c z‖) +
      C2 δ ε θ h Λ (Module.finrank ℝ E) a zb * ⟪ee h c z - A (ee h c z), ee h c z⟫) := by
  have S := D.st
  have h0 := S.h0
  have δ0 := N.δ0
  have L0 := N.L0
  have ε0 := N.ε0
  have θ0 := N.θ0
  have t0 : 0 ≤ t := by linarith
  have lf := l2_fo N S f2 inv z
  have f5 := fo_l2 D N hν f2 q2 hΛ Λ0 hk t1 (ee h c z) lf
  obtain ⟨lX, bX⟩ := Xb_l2 (n := n) D hν q2 a0 hA hk f2 mar hz az t1 (ee h c z)
  have hL := lin_part D N hν f2 inv z
  have sv := vel D q2 f2 hk
  have sy := pos D q2 hΛ f2 hk Λ0
  obtain ⟨Tm1, Tm2⟩ := T_mean D z
  have JΛ := J_ge D hΛ (T H h c A z).1
  have gT := pos1 D q2 hk (T H h c A z).1
  have uT := vel1 D q2 hk (T H h c A z).1
  have kT := hk (T H h c A z)
  have eA := hA (ee h c z)
  have ℓ0 := D.A1 (ee h c z)
  have nA := A_le D α1 (ee h c z)
  have vA := vel1 D q2 hk (A (ee h c z))
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (T H h c A z).1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = √Λ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = √(Gs J V z) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Fc δ ε θ h Λ (Module.finrank ℝ E) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √zb := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ⟪ee h c z - A (ee h c z), ee h c z⟫ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(ℓ / a) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have F0 : 0 ≤ F := by rw [hF, Fc]; positivity
  have G2 : G ^ 2 = Gs J V z := by rw [hG]; exact Real.sq_sqrt (S.Gs_nonneg z)
  have g2 : g ^ 2 = Λ := by rw [hg]; exact Real.sq_sqrt Λ0
  have y2 : y ^ 2 = zb := by rw [hy]; exact Real.sq_sqrt (a0.le.trans az)
  have r2 : r ^ 2 = ℓ / a := by rw [hr]; exact Real.sq_sqrt (div_nonneg (by rw [hℓ]; exact ℓ0) a0.le)
  rw [← hu] at Tm2 JΛ gT uT
  rw [← hℓ, ← he] at bX eA
  rw [← he] at f5 vA nA lX lf
  rw [← hF] at f5
  rw [← hd] at sv
  rw [← hd, ← hg] at sy
  have n0 := norm_nonneg e
  have er : ‖e‖ ≤ r := by
    refine le_of_sq_le_sq ?_ r0
    rw [r2, le_div_iff₀ a0]; linarith
  -- the five terms
  have i1 := corr N S f2 inv hν hc D.c1 a0 a1 hA u e (sg := 1.04 * (t * G)) (su := 1.42 * (t * g * G)) (sv := 1.42 * (t * d)) (sy := 1.04 * (t * g * d))
    (S4 := t * S4) (by positivity) (by positivity) (by positivity) (by positivity) (mul_nonneg t0 S0) (gT.trans (by
      have : 1.08 * t ^ 2 * ⟪u, J u⟫ ≤ 1.08 * t ^ 2 * G ^ 2 := by rw [G2]; gcongr
      nlinarith [sq_nonneg (t * G)])) (uT.trans (by
      have : 2 * t ^ 2 * ‖u‖ ^ 2 ≤ 2 * t ^ 2 * (g ^ 2 * G ^ 2) := by
        rw [G2, g2]; gcongr; exact JΛ.trans (mul_le_mul_of_nonneg_left Tm2 Λ0)
      nlinarith [sq_nonneg (t * g * G)])) sv sy h4
  obtain ⟨lv, lg, lH⟩ := l2_norms N S f2
  obtain ⟨-, ⟨lR, bR⟩, -, -⟩ := l2_vecs N S f2
  have cR := Rb_cont N
  have cs := N.cs
  have m1 : Measurable fun w : E × E => ⟪e, Rb p K m (mid h w) w.2⟫ := by
    have : Continuous fun w : E × E => ⟪e, Rb p K m (mid h w) w.2⟫ := by unfold mid; fun_prop
    exact this.measurable
  have m2 : Measurable fun w : E × E => ⟪e, s (mid h w) + H (mid h w - m)⟫ := by
    have : Continuous fun w : E × E => ⟪e, s (mid h w) + H (mid h w - m)⟫ := by unfold mid; fun_prop
    exact this.measurable
  obtain ⟨r1, b1⟩ := dom (C := ‖e‖) m1 lR fun w => abs_real_inner_le_norm _ _
  obtain ⟨r3, b3⟩ := dom (C := ‖e‖ * ε) m2 lH fun w => (abs_real_inner_le_norm _ _).trans (by
    have := mul_le_mul_of_nonneg_left (N.score (mid h w)) (norm_nonneg e); linarith)
  have l2 : MemLp (fun w : E × E => ⟪A e, w.2⟫) 2 μ := (dom (C := ‖A e‖) (by fun_prop) lv fun w => abs_real_inner_le_norm _ _).1
  have i2 := csb l2 r1 (x := 1.42 * (t * ‖e‖)) (by positivity) (by positivity) (vA.trans (by
      have : 2 * t ^ 2 * ‖A e‖ ^ 2 ≤ 2 * t ^ 2 * ‖e‖ ^ 2 := by gcongr
      nlinarith [sq_nonneg (t * ‖e‖)])) (b1 _ (bR _ sv))
  have i3 := csb (f2.2 (T H h c A z)) r3 (x := t * G) (by positivity) (by positivity) (kT.trans (by
      rw [mul_pow, G2]; gcongr)) (b3 _ sy)
  have i4 := csb lX lf (x := 2 * (t * y * r)) (by positivity) (by positivity) (bX.trans (le_of_eq (by
      rw [mul_pow, mul_pow, mul_pow, y2, r2]; ring))) f5
  -- the sum
  have lL : MemLp (fun o : (E × E) × (B × E) => lin m (T H h c A z) o.1) 2 (PP μ ν) := l2_0 f2 _
  have split2 : ∫ o : (E × E) × (B × E), Q0 H n K m h c z o.1 o.2.1 * ⟪e, fo H s n K m h o.1 o.2.1⟫ ∂PP μ ν =
      ∫ o : (E × E) × (B × E), lin m (T H h c A z) o.1 * ⟪e, fo H s n K m h o.1 o.2.1⟫ ∂PP μ ν +
      ∫ o : (E × E) × (B × E), Xb n K A m h e o.1 o.2.1 * ⟪e, fo H s n K m h o.1 o.2.1⟫ ∂PP μ ν := by
    rw [← integral_add (mulI lL lf) (mulI lX lf)]
    refine integral_congr_ae (.of_forall fun o => ?_)
    simp only [Q0_eq (A := A), ← he]; ring
  rw [← he, ← hu] at hL
  rw [Rm, ← he, split2, hL]
  obtain ⟨I1, h1⟩ : ∃ x, x = ∫ w, ⟪u, mid h w - m⟫ * ⟪e, Rb p K m (mid h w) w.2⟫ ∂μ := ⟨_, rfl⟩
  obtain ⟨I2, h2⟩ : ∃ x, x = ∫ w : E × E, ⟪A e, w.2⟫ * ⟪e, Rb p K m (mid h w) w.2⟫ ∂μ := ⟨_, rfl⟩
  obtain ⟨I3, h3⟩ : ∃ x, x = ∫ w, lin m (T H h c A z) w * ⟪e, s (mid h w) + H (mid h w - m)⟫ ∂μ := ⟨_, rfl⟩
  obtain ⟨I4, h5⟩ : ∃ x, x = ∫ o : (E × E) × (B × E), Xb n K A m h e o.1 o.2.1 * ⟪e, fo H s n K m h o.1 o.2.1⟫ ∂PP μ ν := ⟨_, rfl⟩
  obtain ⟨I5, h6⟩ : ∃ x, x = ∫ o : (E × E) × (B × E), ⟪e, fo H s n K m h o.1 o.2.1⟫ ^ 2 ∂PP μ ν := ⟨_, rfl⟩
  have p5 : 0 ≤ I5 := by rw [h6]; exact integral_nonneg fun _ => sq_nonneg _
  rw [← h1] at i1
  rw [← h2] at i2
  rw [← h3] at i3
  rw [← h5] at i4
  rw [← h6] at f5
  have hℓ2 : ⟪e - A e, e⟫ = ℓ := by rw [hℓ, he]
  rw [← h1, ← h2, ← h3, ← h5, ← h6, hℓ2, C1, C2, ← hF, ← hd, ← hg, ← hG, ← hy]
  exact sum_le t1 G0 n0 a0 δ0 d0 h0.le ε0 ε1 g0 L0 S0 y0 r0 F0 (by
    rw [hF, Fc, ← hd, ← hg]
    have : 0 ≤ h * ε * (g * d) := by positivity
    linarith) er r2 i1 i2 i3 i4 p5 f5

end RTS.GsrClose
