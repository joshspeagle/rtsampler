import RTS.LargeData.GaussianRates.NearGaussianSizes
import RTS.Accuracy.Contraction.PositionDependentErrors

/-!
# The constants, and the size of the forcing (paper: `prop:near-gauss`)

The constants `Fc`, `C1`, `C2`, `et` of the statement, and the sizes of the forcing (`fo_l2`) and of the part of the linear step that depends on the batch
(`Xb_l2`). `GsrClose` combines them.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrNear

open RateEnergy RateKernel ChainStep RandomStep NoiseLimit DampCov DampLimit GsrForm GsrPair GsrCore GsrLoss GsrStat GsrDef GsrCorr GsrSize

/-- The size of the change of one kick. `d` is the dimension. -/
noncomputable def Fc (δ ε θ h Λ d : ℝ) : ℝ := 2.5 * δ * √d + 1.9 * h * ε * (√Λ * √d) + 1.8 * θ

/-- The factor of the terms that couple the position with the kick. `a` is the smallest eigenvalue of the mean damping and `S4²` bounds the fourth moment of
the velocity. -/
noncomputable def C1 (δ L ε h Λ d a S4 : ℝ) : ℝ :=
  2.1 * h * ε * (√Λ * √d) + 2 / a * (1.5 * δ ^ 2 * √d + 5.5 * h * δ * (√Λ * √d) + 1.7 * h * L * S4)

/-- The factor of the terms that are quadratic in the kick. `zb` bounds the variance of the noise in one kick. -/
noncomputable def C2 (δ ε θ h Λ d a zb : ℝ) : ℝ := Fc δ ε θ h Λ d * (2 + 4 * √zb + Fc δ ε θ h Λ d) / a

/-- **The relative change of the second moments**, up to a numerical factor. `r` is the rate of loss `rl`. -/
noncomputable def et (δ L ε θ h Λ d a zb S4 r : ℝ) : ℝ := C1 δ L ε h Λ d a S4 / (2 * √(r * a)) + C2 δ ε θ h Λ d a zb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]
variable {p : B → ℝ} {A H J V : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ q α l δ L ε θ Λ a zb S4 t : ℝ}

/-- The part of the linear step that depends on the batch. -/
noncomputable def Xb (n : B → E → E) (K : B → E → E →L[ℝ] E) (A : E →L[ℝ] E) (m : E) (h : ℝ) (e : E) (w : E × E) (b : B) : ℝ :=
  ⟪K b m e - A e, w.2⟫ + h * ⟪e, n b m⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Q0_eq (z w : E × E) (b : B) : Q0 H n K m h c z w b = lin m (T H h c A z) w + Xb n K A m h (ee h c z) w b := by
  simp only [Q0, Xb, lin, T, inner_sub_left, inner_add_left]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mean step in terms of the midpoint. -/
theorem lin_T (z w : E × E) : lin m (T H h c A z) w = ⟪(T H h c A z).1, mid h w - m⟫ + ⟪A (ee h c z), w.2⟫ := by
  have : mid h w - m = (w.1 - m) + (h / 2) • w.2 := by unfold mid; abel
  rw [this]
  simp only [lin, T, inner_sub_left, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

section bound

variable (D : Dat p (fun b => K b m) A H J V h c σ q α l) (N : Near p H s n K m h δ L ε θ) (hν : ∀ b, ν.real {b} = p b)
  (f2 : Fin2 m μ) (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ)
  (q2 : q ≤ 2) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (Λ0 : 0 ≤ Λ) (α1 : α ≤ 1)
  (a0 : 0 < a) (a1 : a ≤ 1) (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - A e, e⟫)
  (hk : ∀ z, ∫ w, lin m z w ^ 2 ∂μ ≤ t ^ 2 * Gs J V z)

include D N hν f2 q2 hΛ Λ0 hk in
omit inv [IsProbabilityMeasure μ] in
/-- The size of the forcing. -/
theorem fo_l2 [IsProbabilityMeasure μ] (t1 : 1 ≤ t) (e : E) (lf : MemLp (fun o : (E × E) × (B × E) => ⟪e, fo H s n K m h o.1 o.2.1⟫) 2 (PP μ ν)) :
    ∫ o : (E × E) × (B × E), ⟪e, fo H s n K m h o.1 o.2.1⟫ ^ 2 ∂PP μ ν ≤ (‖e‖ * (t * Fc δ ε θ h Λ (Module.finrank ℝ E))) ^ 2 := by
  have S := D.st
  have h0 := S.h0
  have δ0 := N.δ0
  have ε0 := N.ε0
  have θ0 := N.θ0
  obtain ⟨lv, -, lH⟩ := l2_norms N S f2
  have sv := vel D q2 f2 hk
  have sy := pos D q2 hΛ f2 hk Λ0
  obtain ⟨d, hd⟩ : ∃ d, d = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = √Λ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have g0 : 0 ≤ g := by rw [hg]; positivity
  rw [← hd] at sv
  rw [← hd, ← hg] at sy
  rw [bat hν (G := fun w b => ⟪e, fo H s n K m h w b⟫ ^ 2) lf.integrable_sq]
  have pt : ∀ w : E × E, ∑ b, p b * ⟪e, fo H s n K m h w b⟫ ^ 2 ≤
      ‖e‖ ^ 2 * (3 * δ ^ 2) * ‖w.2‖ ^ 2 + ‖e‖ ^ 2 * (3 * (h * ε) ^ 2) * ‖H (mid h w - m)‖ ^ 2 + ‖e‖ ^ 2 * (3 * θ ^ 2) := fun w => by
    have k1 : ∀ b, p b * ⟪e, fo H s n K m h w b⟫ ^ 2 ≤ ‖e‖ ^ 2 * (p b * ‖fo H s n K m h w b‖ ^ 2) := fun b => by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e (fo H s n K m h w b)) 2
      rw [sq_abs, mul_pow] at this
      calc _ ≤ p b * (‖e‖ ^ 2 * ‖fo H s n K m h w b‖ ^ 2) := mul_le_mul_of_nonneg_left this (S.p0 b)
        _ = _ := by ring
    refine (sum_le_sum fun b _ => k1 b).trans ?_
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (fo_sq N S.p0 S.p1 w) (sq_nonneg ‖e‖)
    linarith
  have i1 := lv.integrable_sq.const_mul (‖e‖ ^ 2 * (3 * δ ^ 2))
  have i2 := lH.integrable_sq.const_mul (‖e‖ ^ 2 * (3 * (h * ε) ^ 2))
  have i0 : Integrable (fun w => ∑ b, p b * ⟪e, fo H s n K m h w b⟫ ^ 2) μ := by
    refine ((i1.add i2).add (integrable_const (‖e‖ ^ 2 * (3 * θ ^ 2)))).mono' ?_ (.of_forall fun w => ?_)
    · have cK := N.cK
      have cn := N.cn
      have cs := N.cs
      have : Continuous fun w => ∑ b, p b * ⟪e, fo H s n K m h w b⟫ ^ 2 := by unfold fo mid; fun_prop
      exact this.aestronglyMeasurable
    · rw [norm_eq_abs, abs_of_nonneg (sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _))]; exact pt w
  refine (integral_mono i0 ((i1.add i2).add (integrable_const _)) pt).trans ?_
  have e1 : ∫ w : E × E, (‖e‖ ^ 2 * (3 * δ ^ 2) * ‖w.2‖ ^ 2 + ‖e‖ ^ 2 * (3 * (h * ε) ^ 2) * ‖H (mid h w - m)‖ ^ 2 + ‖e‖ ^ 2 * (3 * θ ^ 2)) ∂μ =
      ‖e‖ ^ 2 * (3 * δ ^ 2) * ∫ w : E × E, ‖w.2‖ ^ 2 ∂μ + ‖e‖ ^ 2 * (3 * (h * ε) ^ 2) * ∫ w : E × E, ‖H (mid h w - m)‖ ^ 2 ∂μ + ‖e‖ ^ 2 * (3 * θ ^ 2) := by
    rw [RateEss.int3 i1 i2 (integrable_const _), integral_const_mul, integral_const_mul]; simp
  refine (le_of_eq e1).trans ?_
  have t2 : 1 ≤ t ^ 2 := by nlinarith
  have t0 : 0 ≤ t := by linarith
  calc _ ≤ ‖e‖ ^ 2 * (3 * δ ^ 2) * (1.42 * (t * d)) ^ 2 + ‖e‖ ^ 2 * (3 * (h * ε) ^ 2) * (1.04 * (t * g * d)) ^ 2 + ‖e‖ ^ 2 * (3 * θ ^ 2) := by gcongr
    _ ≤ ‖e‖ ^ 2 * (3 * δ ^ 2) * (1.42 * (t * d)) ^ 2 + ‖e‖ ^ 2 * (3 * (h * ε) ^ 2) * (1.04 * (t * g * d)) ^ 2 + ‖e‖ ^ 2 * (3 * θ ^ 2) * t ^ 2 := by
        linarith [le_mul_of_one_le_right (by positivity : 0 ≤ ‖e‖ ^ 2 * (3 * θ ^ 2)) t2]
    _ = ‖e‖ ^ 2 * t ^ 2 * (6.0492 * (δ * d) ^ 2 + 3.2448 * (h * ε * (g * d)) ^ 2 + 3 * θ ^ 2) := by ring
    _ ≤ ‖e‖ ^ 2 * t ^ 2 * (2.5 * δ * d + 1.9 * h * ε * (g * d) + 1.8 * θ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have x0 : 0 ≤ δ * d := by positivity
        have y0 : 0 ≤ h * ε * (g * d) := by positivity
        nlinarith [mul_nonneg x0 y0, mul_nonneg x0 θ0, mul_nonneg y0 θ0, sq_nonneg (δ * d), sq_nonneg (h * ε * (g * d)), sq_nonneg θ]
    _ = _ := by rw [Fc, ← hd, ← hg]; ring

include D hν q2 hA a0 hk in
omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
/-- The part of the linear step that depends on the batch is of the size of the damping. -/
theorem Xb_l2 [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] [BorelSpace E] (f2 : Fin2 m μ)
    (mar : ∀ e, chi p (fun b => K b m) A e / (1 - q / 4) ≤ ⟪e - A e, e⟫)
    (hz : ∀ e, ∑ b, p b * (h * ⟪e, n b m⟫) ^ 2 ≤ zb * ‖e‖ ^ 2) (az : a ≤ zb) (t1 : 1 ≤ t) (e : E) :
    MemLp (fun o : (E × E) × (B × E) => Xb n K A m h e o.1 o.2.1) 2 (PP μ ν) ∧
      ∫ o : (E × E) × (B × E), Xb n K A m h e o.1 o.2.1 ^ 2 ∂PP μ ν ≤ 4 * t ^ 2 * zb / a * ⟪e - A e, e⟫ := by
  have S := D.st
  have l : ∀ u : E, MemLp (fun w : E × E => ⟪u, w.2⟫) 2 μ := fun u => by
    have := f2.2 (0, u)
    have e : (fun w : E × E => ⟪u, w.2⟫) = lin m (0, u) := by funext w; simp [lin]
    rw [e]; exact this
  have lb : ∀ b, MemLp (fun w : E × E => Xb n K A m h e w b) 2 μ := fun b => (l _).add (memLp_const _)
  have lX : MemLp (fun o : (E × E) × (B × E) => Xb n K A m h e o.1 o.2.1) 2 (PP μ ν) := l2_bat (G := fun w b => Xb n K A m h e w b) lb
  refine ⟨lX, ?_⟩
  rw [bat hν (G := fun w b => Xb n K A m h e w b ^ 2) lX.integrable_sq, integral_finsetSum _ fun b _ => (lb b).integrable_sq.const_mul _]
  have k1 : ∀ b, ∫ w, p b * Xb n K A m h e w b ^ 2 ∂μ ≤ 2 * t ^ 2 * (p b * ⟪K b m e - A e, V (K b m e - A e)⟫) + 2 * (p b * (h * ⟪e, n b m⟫) ^ 2) := fun b => by
    rw [integral_const_mul]
    have a1 : ∫ w, Xb n K A m h e w b ^ 2 ∂μ ≤ ∫ w : E × E, (2 * ⟪K b m e - A e, w.2⟫ ^ 2 + 2 * (h * ⟪e, n b m⟫) ^ 2) ∂μ :=
      integral_mono (lb b).integrable_sq (((l _).integrable_sq.const_mul _).add (integrable_const _)) fun w => by
        simp only [Xb]; nlinarith [sq_nonneg (⟪K b m e - A e, w.2⟫ - h * ⟪e, n b m⟫)]
    have a2 : ∫ w : E × E, (2 * ⟪K b m e - A e, w.2⟫ ^ 2 + 2 * (h * ⟪e, n b m⟫) ^ 2) ∂μ =
        2 * ∫ w : E × E, ⟪K b m e - A e, w.2⟫ ^ 2 ∂μ + 2 * (h * ⟪e, n b m⟫) ^ 2 := by
      rw [integral_add ((l _).integrable_sq.const_mul _) (integrable_const _), integral_const_mul]; simp
    have a3 : ∫ w : E × E, ⟪K b m e - A e, w.2⟫ ^ 2 ∂μ ≤ t ^ 2 * ⟪K b m e - A e, V (K b m e - A e)⟫ := by
      have := hk (0, K b m e - A e)
      have e : ∀ w : E × E, lin m (0, K b m e - A e) w = ⟪K b m e - A e, w.2⟫ := fun w => by simp [lin]
      simp only [e] at this
      simpa [Gs] using this
    have := mul_le_mul_of_nonneg_left (a1.trans (a2.le.trans (by linarith :
      _ ≤ 2 * (t ^ 2 * ⟪K b m e - A e, V (K b m e - A e)⟫) + 2 * (h * ⟪e, n b m⟫) ^ 2))) (S.p0 b)
    linarith
  refine (sum_le_sum fun b _ => k1 b).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have q0 : 0 < 1 - q / 4 := by linarith
  have k2 : ∑ b, p b * ⟪K b m e - A e, V (K b m e - A e)⟫ ≤ ⟪e - A e, e⟫ := by
    refine le_trans ?_ (mar e)
    rw [chi, le_div_iff₀ q0, sum_mul]
    refine sum_le_sum fun b _ => ?_
    have := mul_le_mul_of_nonneg_left (S.V_le (K b m e - A e)) (S.p0 b)
    linarith
  have k3 := hz e
  have k4 := hA e
  have z0 : 0 ≤ zb := a0.le.trans az
  have ℓ0 := D.A1 e
  have t2 : 1 ≤ t ^ 2 := by nlinarith
  have k5 : zb * ‖e‖ ^ 2 ≤ zb / a * ⟪e - A e, e⟫ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ a0]; nlinarith [mul_le_mul_of_nonneg_left k4 z0]
  have k6 : ⟪e - A e, e⟫ ≤ zb / a * ⟪e - A e, e⟫ := le_mul_of_one_le_left ℓ0 (by rw [le_div_iff₀ a0]; linarith)
  have k7 : zb / a * ⟪e - A e, e⟫ ≤ t ^ 2 * (zb / a * ⟪e - A e, e⟫) := le_mul_of_one_le_left (by positivity) t2
  have k8 := mul_le_mul_of_nonneg_left (k2.trans k6) (by positivity : 0 ≤ 2 * t ^ 2)
  have e9 : 4 * t ^ 2 * zb / a * ⟪e - A e, e⟫ = 2 * t ^ 2 * (zb / a * ⟪e - A e, e⟫) + 2 * (t ^ 2 * (zb / a * ⟪e - A e, e⟫)) := by ring
  rw [e9]; linarith

end bound

end RTS.GsrNear
