import RTS.LargeData.GaussianRates.SecondMomentsNear

/-!
# The velocity before the refresh and the move of the midpoint (paper: `prop:near-gauss`)

The refresh is an average with an independent centered vector, so the moments of the velocity before the refresh, times `c²` or `c⁴`, are at most the moments
after it. The midpoint moves by `(h / 2) (w + v')` in one step, where `w` is the velocity before the refresh and `v'` the one after it.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrVel

open RatePair RateEnergy RateKernel ChainStep RandomStep NoiseLimit DampCov DampLimit RateEss GsrStat GsrDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The fourth moment of the norm is larger after an independent centered vector is added. -/
theorem jen4 (x : E) (σ : ℝ) : ENNReal.ofReal (‖x‖ ^ 4) ≤ ∫⁻ ζ, ENNReal.ofReal (‖x + σ • ζ‖ ^ 4) ∂stdGaussian E := by
  obtain ⟨g1, g2, -⟩ := gm x
  have n2 : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.integrable_sq
  have e : ∀ ζ : E, ‖x + σ • ζ‖ ^ 2 = ‖x‖ ^ 2 + 2 * σ * ⟪x, ζ⟫ + σ ^ 2 * ‖ζ‖ ^ 2 := fun ζ => by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
  have k : ‖x‖ ^ 2 ≤ ∫ ζ, ‖x + σ • ζ‖ ^ 2 ∂stdGaussian E := by
    simp only [e]
    rw [int3 (integrable_const _) ((g1.integrable one_le_two).const_mul _) (n2.const_mul _), integral_const_mul, g2, integral_const_mul]
    have : 0 ≤ ∫ ζ : E, ‖ζ‖ ^ 2 ∂stdGaussian E := integral_nonneg fun _ => sq_nonneg _
    simp; positivity
  have j := jens (a := stdGaussian E) (X := fun ζ => ‖x + σ • ζ‖ ^ 2) (by fun_prop)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (j.trans (le_of_eq (lintegral_congr fun ζ => by congr 1; ring)))
  calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) k 2

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]
variable {p : B → ℝ} {A H J V : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ q δ L ε θ : ℝ}

/-- The midpoint after the step. -/
noncomputable def ym (s : E → E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (h c σ : ℝ) (o : (E × E) × (B × E)) : E := mid h (Fs s n K h c σ o)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem ym_sub (o : (E × E) × (B × E)) : ym s n K h c σ o - mid h o.1 = (h / 2) • (wv s n K h o + (Fs s n K h c σ o).2) := by
  rw [ym, Fs_eq]; simp only [mid]; module

variable (N : Near p H s n K m h δ L ε θ) (f2 : Fin2 m μ) (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ)
include N f2 inv

/-- The second moments of the velocity before the refresh. -/
theorem w_sq (hν : ∀ b, ν.real {b} = p b) (p1 : ∑ b, p b = 1) (h0 : h ≠ 0) (u : E) :
    c ^ 2 * ∫ o, ⟪u, wv s n K h o⟫ ^ 2 ∂PP μ ν ≤ ∫ z, ⟪u, z.2⟫ ^ 2 ∂μ := by
  have F := mp (Fs_meas (h := h) (c := c) (σ := σ) N.cs N.cn N.cK) inv
  have lw := l2_w N.cs N.cn N.cK f2 inv h0 u
  rw [← ch F (g := fun z => ⟪u, z.2⟫ ^ 2) (by fun_prop)]
  have e : ∀ o, ⟪u, (Fs s n K h c σ o).2⟫ = c * ⟪u, wv s n K h o⟫ + ⟪σ • u, o.2.2⟫ := fun o => by
    rw [Fs_eq]; simp only [inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  simp only [e]
  have k := sqC (μ := μ) hν p1 (G := fun w b => c * ⟪u, vk s n K h b (mid h w) w.2⟫) (lw.const_mul c) (σ • u)
  have k2 : ∀ o : (E × E) × (B × E), (c * ⟪u, wv s n K h o⟫) ^ 2 = c ^ 2 * ⟪u, wv s n K h o⟫ ^ 2 := fun o => by ring
  have k3 : ∫ o, (c * ⟪u, wv s n K h o⟫) ^ 2 ∂PP μ ν = c ^ 2 * ∫ o, ⟪u, wv s n K h o⟫ ^ 2 ∂PP μ ν := by
    simp only [k2]; exact integral_const_mul _ _
  have k4 : ∫ o, (c * ⟪u, wv s n K h o⟫ + ⟪σ • u, o.2.2⟫) ^ 2 ∂PP μ ν = ∫ o, (c * ⟪u, wv s n K h o⟫) ^ 2 ∂PP μ ν + ‖σ • u‖ ^ 2 := k
  rw [k4, k3]
  linarith [sq_nonneg ‖σ • u‖]

/-- The move of the midpoint in one direction. -/
theorem move (hν : ∀ b, ν.real {b} = p b) (p1 : ∑ b, p b = 1) (h0 : h ≠ 0) (hc : 1 / 2 ≤ c) (u : E) {x : ℝ} (hx : ∫ z, ⟪u, z.2⟫ ^ 2 ∂μ ≤ x ^ 2) :
    MemLp (fun o => ⟪u, ym s n K h c σ o - mid h o.1⟫) 2 (PP μ ν) ∧ ∫ o, ⟪u, ym s n K h c σ o - mid h o.1⟫ ^ 2 ∂PP μ ν ≤ 2.5 * (h * x) ^ 2 := by
  have F := mp (Fs_meas (h := h) (c := c) (σ := σ) N.cs N.cn N.cK) inv
  have lw := l2_w N.cs N.cn N.cK f2 inv h0 u
  have lv : MemLp (fun o => ⟪u, (Fs s n K h c σ o).2⟫) 2 (PP μ ν) := by
    have := l2_1 N.cs N.cn N.cK f2 inv (0, u)
    have e : (fun o => ⟪u, (Fs s n K h c σ o).2⟫) = fun o => lin m (0, u) (Fs s n K h c σ o) := by funext o; simp [lin]
    rw [e]; exact this
  have e : ∀ o, ⟪u, ym s n K h c σ o - mid h o.1⟫ = h / 2 * ⟪u, wv s n K h o⟫ + h / 2 * ⟪u, (Fs s n K h c σ o).2⟫ := fun o => by
    rw [ym_sub, inner_smul_right, inner_add_right]; ring
  simp only [e]
  have l := (lw.const_mul (h / 2)).add (lv.const_mul (h / 2))
  refine ⟨l, ?_⟩
  have a1 := w_sq N f2 inv hν p1 h0 u
  have a2 : ∫ o, ⟪u, (Fs s n K h c σ o).2⟫ ^ 2 ∂PP μ ν = ∫ z, ⟪u, z.2⟫ ^ 2 ∂μ := ch F (g := fun z => ⟪u, z.2⟫ ^ 2) (by fun_prop)
  have i0 : 0 ≤ ∫ o, ⟪u, wv s n K h o⟫ ^ 2 ∂PP μ ν := integral_nonneg fun _ => sq_nonneg _
  have a3 : ∫ o, ⟪u, wv s n K h o⟫ ^ 2 ∂PP μ ν ≤ 4 * x ^ 2 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ c ^ 2 - 1 / 4) i0]
  calc ∫ o, (h / 2 * ⟪u, wv s n K h o⟫ + h / 2 * ⟪u, (Fs s n K h c σ o).2⟫) ^ 2 ∂PP μ ν ≤
        ∫ o, (h ^ 2 / 2 * ⟪u, wv s n K h o⟫ ^ 2 + h ^ 2 / 2 * ⟪u, (Fs s n K h c σ o).2⟫ ^ 2) ∂PP μ ν :=
        integral_mono l.integrable_sq ((lw.integrable_sq.const_mul _).add (lv.integrable_sq.const_mul _)) fun o => by
          simp only
          nlinarith [sq_nonneg (h * (⟪u, wv s n K h o⟫ - ⟪u, (Fs s n K h c σ o).2⟫))]
    _ = h ^ 2 / 2 * ∫ o, ⟪u, wv s n K h o⟫ ^ 2 ∂PP μ ν + h ^ 2 / 2 * ∫ o, ⟪u, (Fs s n K h c σ o).2⟫ ^ 2 ∂PP μ ν := by
        rw [integral_add (lw.integrable_sq.const_mul _) (lv.integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ h ^ 2 / 2 * (4 * x ^ 2) + h ^ 2 / 2 * x ^ 2 := by rw [a2]; gcongr
    _ = _ := by ring

omit f2 in
/-- The fourth moment of the velocity before the refresh. -/
theorem w_four {x : ℝ} (h4 : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal x) :
    ∫⁻ o, ENNReal.ofReal (‖c • wv s n K h o‖ ^ 4) ∂PP μ ν ≤ ENNReal.ofReal x := by
  have mF := Fs_meas (h := h) (c := c) (σ := σ) N.cs N.cn N.cK
  have F := mp mF inv
  have mw := wv_meas (h := h) N.cs N.cn N.cK
  refine le_trans ?_ h4
  have e : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 4) ∂μ = ∫⁻ o, ENNReal.ofReal (‖(Fs s n K h c σ o).2‖ ^ 4) ∂PP μ ν :=
    (F.lintegral_comp (f := fun z : E × E => ENNReal.ofReal (‖z.2‖ ^ 4)) (by fun_prop)).symm
  have m1 : Measurable fun o => ENNReal.ofReal (‖c • wv s n K h o‖ ^ 4) := by fun_prop
  have m2 : Measurable fun o => ENNReal.ofReal (‖(Fs s n K h c σ o).2‖ ^ 4) := (mF.snd.norm.pow_const 4).ennreal_ofReal
  rw [e, PP, lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable]
  refine lintegral_mono fun z => ?_
  rw [lintegral_prod (fun y => ENNReal.ofReal (‖c • wv s n K h (z, y)‖ ^ 4)) (m1.comp measurable_prodMk_left).aemeasurable,
    lintegral_prod (fun y => ENNReal.ofReal (‖(Fs s n K h c σ (z, y)).2‖ ^ 4)) (m2.comp measurable_prodMk_left).aemeasurable]
  refine lintegral_mono fun b => ?_
  have k := jen4 (c • vk s n K h b (mid h z) z.2) σ
  have k2 : ∫⁻ _ : E, ENNReal.ofReal (‖c • vk s n K h b (mid h z) z.2‖ ^ 4) ∂stdGaussian E = ENNReal.ofReal (‖c • vk s n K h b (mid h z) z.2‖ ^ 4) := by
    simp
  exact k2.le.trans k

omit f2 in
/-- The product of the new velocity and the move of the midpoint. -/
theorem prod_sq (hc : 1 / 2 ≤ c) {x : ℝ} (h4 : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal (x ^ 2)) :
    MemLp (fun o => ‖(Fs s n K h c σ o).2‖ * ‖ym s n K h c σ o - mid h o.1‖) 2 (PP μ ν) ∧
      ∫ o, (‖(Fs s n K h c σ o).2‖ * ‖ym s n K h c σ o - mid h o.1‖) ^ 2 ∂PP μ ν ≤ 2.5 * (h * x) ^ 2 := by
  have mF := Fs_meas (h := h) (c := c) (σ := σ) N.cs N.cn N.cK
  have F := mp mF inv
  have mw := wv_meas (h := h) N.cs N.cn N.cK
  have w4 := w_four N inv h4
  have v4 : ∫⁻ o, ENNReal.ofReal (‖(Fs s n K h c σ o).2‖ ^ 4) ∂PP μ ν ≤ ENNReal.ofReal (x ^ 2) := by
    rw [F.lintegral_comp (f := fun z : E × E => ENNReal.ofReal (‖z.2‖ ^ 4)) (by fun_prop)]; exact h4
  have fin : ∀ {f : (E × E) × (B × E) → ℝ}, Measurable f → (∀ o, 0 ≤ f o) → ∫⁻ o, ENNReal.ofReal (f o) ∂PP μ ν ≤ ENNReal.ofReal (x ^ 2) →
      Integrable f (PP μ ν) ∧ ∫ o, f o ∂PP μ ν ≤ x ^ 2 := fun {f} mf f0 hf => by
    have i : Integrable f (PP μ ν) := ⟨mf.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall f0)]; exact hf.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨i, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall f0)] at hf
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg x)).mp hf
  obtain ⟨i1, j1⟩ := fin (by fun_prop) (fun o => by positivity) w4
  obtain ⟨i2, j2⟩ := fin (mF.snd.norm.pow_const 4) (fun o => by positivity) v4
  have pt : ∀ o, (‖(Fs s n K h c σ o).2‖ * ‖ym s n K h c σ o - mid h o.1‖) ^ 2 ≤
      h ^ 2 * ‖c • wv s n K h o‖ ^ 4 + 3 / 2 * h ^ 2 * ‖(Fs s n K h c σ o).2‖ ^ 4 := fun o => by
    obtain ⟨a, ha⟩ : ∃ a, a = ‖(Fs s n K h c σ o).2‖ := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = ‖wv s n K h o‖ := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
    have b0 : 0 ≤ b := by rw [hb]; exact norm_nonneg _
    have c0 : 0 ≤ c := by linarith
    have t : ‖wv s n K h o + (Fs s n K h c σ o).2‖ ^ 2 ≤ 2 * b ^ 2 + 2 * a ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (wv s n K h o) (Fs s n K h c σ o).2) 2
      rw [← ha, ← hb] at this; nlinarith [sq_nonneg (a - b)]
    have hb4 : b ^ 4 ≤ 16 * (c * b) ^ 4 := by
      have : (1 / 2 : ℝ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
      rw [mul_pow]; nlinarith [pow_nonneg b0 4]
    rw [ym_sub, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg c0, ← ha, ← hb]
    calc (a * (|h / 2| * ‖wv s n K h o + (Fs s n K h c σ o).2‖)) ^ 2 = a ^ 2 * (h ^ 2 / 4) * ‖wv s n K h o + (Fs s n K h c σ o).2‖ ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ a ^ 2 * (h ^ 2 / 4) * (2 * b ^ 2 + 2 * a ^ 2) := by gcongr
      _ = h ^ 2 / 2 * (a ^ 2 * b ^ 2) + h ^ 2 / 2 * a ^ 4 := by ring
      _ ≤ h ^ 2 / 2 * (2 * a ^ 4 + b ^ 4 / 8) + h ^ 2 / 2 * a ^ 4 := by
          have : a ^ 2 * b ^ 2 ≤ 2 * a ^ 4 + b ^ 4 / 8 := by nlinarith [sq_nonneg (4 * a ^ 2 - b ^ 2)]
          gcongr
      _ ≤ h ^ 2 / 2 * (2 * a ^ 4 + 16 * (c * b) ^ 4 / 8) + h ^ 2 / 2 * a ^ 4 := by gcongr
      _ = _ := by ring
  have i3 : Integrable (fun o => h ^ 2 * ‖c • wv s n K h o‖ ^ 4 + 3 / 2 * h ^ 2 * ‖(Fs s n K h c σ o).2‖ ^ 4) (PP μ ν) :=
    (i1.const_mul _).add (i2.const_mul _)
  have my : Measurable (ym s n K h c σ) := by
    have : Measurable (mid h : E × E → E) := by unfold mid; fun_prop
    exact this.comp mF
  have mm : Measurable fun o : (E × E) × (B × E) => mid h o.1 := by unfold mid; fun_prop
  have m : Measurable fun o => ‖(Fs s n K h c σ o).2‖ * ‖ym s n K h c σ o - mid h o.1‖ := mF.snd.norm.mul (my.sub mm).norm
  have i4 : Integrable (fun o => (‖(Fs s n K h c σ o).2‖ * ‖ym s n K h c σ o - mid h o.1‖) ^ 2) (PP μ ν) :=
    i3.mono' (m.pow_const 2).aestronglyMeasurable (.of_forall fun o => by rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pt o)
  refine ⟨(memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr i4, (integral_mono i4 i3 pt).trans ?_⟩
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  have h2 := sq_nonneg h
  calc _ ≤ h ^ 2 * x ^ 2 + 3 / 2 * h ^ 2 * x ^ 2 := by gcongr
    _ = _ := by ring

end RTS.GsrVel
