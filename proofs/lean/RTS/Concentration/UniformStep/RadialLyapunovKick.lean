import RTS.Concentration.UniformStep.RadialLyapunov
import RTS.Concentration.UniformStep.UniformStepNearLimit

/-!
# The increment of the radial Lyapunov function in the kick (`lem:unif-far`, used for `thm:uniform`)

`kick_incr`: once `|Y| ≥ ρ₃`, the part of the increment that is decided by the kick is bounded by a random variable of
mean at most `-h/8 + C(h² + h/D)` and second moment at most `C(h² + h/D)`, for every size of `h |Y|`. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarIncr

open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState DstarTurn DstarRadial

/-! ### Random variables with a bound on mean and second moment -/

/-- `X` and `X²` are integrable, with integrals at most `a` and `b`. -/
structure Bd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (a b : ℝ) : Prop where
  i1 : Integrable X P
  i2 : Integrable (fun ω => X ω ^ 2) P
  mean : ∫ ω, X ω ∂P ≤ a
  sq : ∫ ω, X ω ^ 2 ∂P ≤ b

section Bd
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {a b a' b' : ℝ}

theorem Bd.mono (h : Bd P X a b) (ha : a ≤ a') (hb : b ≤ b') : Bd P X a' b' :=
  ⟨h.i1, h.i2, h.mean.trans ha, h.sq.trans hb⟩

theorem Bd.add (h : Bd P X a b) (h' : Bd P Y a' b') : Bd P (fun ω => X ω + Y ω) (a + a') (2 * (b + b')) := by
  have i : Integrable (fun ω => 2 * (X ω ^ 2 + Y ω ^ 2)) P := (h.i2.add h'.i2).const_mul 2
  have le : ∀ ω, (X ω + Y ω) ^ 2 ≤ 2 * (X ω ^ 2 + Y ω ^ 2) := fun ω => by nlinarith [sq_nonneg (X ω - Y ω)]
  have i2 : Integrable (fun ω => (X ω + Y ω) ^ 2) P := by
    refine i.mono' ((h.i1.add h'.i1).aestronglyMeasurable.pow 2) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact le ω
  refine ⟨h.i1.add h'.i1, i2, ?_, ?_⟩
  · rw [integral_add h.i1 h'.i1]; exact add_le_add h.mean h'.mean
  · calc ∫ ω, (X ω + Y ω) ^ 2 ∂P ≤ ∫ ω, 2 * (X ω ^ 2 + Y ω ^ 2) ∂P := integral_mono i2 i le
      _ = 2 * (∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P) := by rw [integral_const_mul, integral_add h.i2 h'.i2]
      _ ≤ _ := by gcongr; exacts [h.sq, h'.sq]

theorem Bd.const [IsProbabilityMeasure P] (k : ℝ) : Bd P (fun _ => k) k (k ^ 2) :=
  ⟨integrable_const _, integrable_const _, by simp, by simp⟩

end Bd

noncomputable def Cs (C₂ : ℝ) (K : ℕ → ℝ) : ℝ := (1 + 3 * C₂) * |K 0| + C₂ * |K 1| + 2 * (1 + 9 * C₂ ^ 2) * |K 1|

theorem Cs_nonneg {C₂ : ℝ} (hC : 0 ≤ C₂) (K : ℕ → ℝ) : 0 ≤ Cs C₂ K := by unfold Cs; positivity

/-- The linear part and the change of `ph` for a variable that is near a number. -/
theorem near_incr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {a ε α C₂ c : ℝ}
    {K : ℕ → ℝ} (h : Near P ε K f a) (ε0 : 0 ≤ ε) (f1 : ∀ ω, f ω ≤ 1) (a1 : a ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hα : |α| ≤ 1)
    (hC : 0 ≤ C₂) :
    Bd P (fun ω => α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a))) (Cs C₂ K * ε) (Cs C₂ K * ε) := by
  have ca : ∀ x : ℝ, x ≤ 1 → c * x ≤ 1 := fun x hx => by nlinarith
  have q := h.integrable_pow 2
  have i0 : Integrable (fun ω => f ω - a) P := h.integrable.sub (integrable_const _)
  have mX : Measurable fun ω => α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a)) := by
    have := h.meas; unfold ph; fun_prop
  have lip : ∀ ω, |ph (c * f ω) - ph (c * a)| ≤ 3 * |f ω - a| := fun ω => by
    refine (ph_lip (ca a a1) (ca _ (f1 ω))).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg c0]
    have := mul_le_mul_of_nonneg_right c1 (abs_nonneg (f ω - a)); linarith
  have sq : ∀ ω, (α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a))) ^ 2 ≤ 2 * (1 + 9 * C₂ ^ 2) * (f ω - a) ^ 2 := fun ω => by
    have h1 : (α * (f ω - a)) ^ 2 ≤ (f ω - a) ^ 2 := by
      rw [mul_pow]; refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hα
    have h2 : (ph (c * f ω) - ph (c * a)) ^ 2 ≤ 9 * (f ω - a) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (lip ω) 2
      rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C₂)
    calc _ ≤ 2 * ((α * (f ω - a)) ^ 2 + (C₂ * (ph (c * f ω) - ph (c * a))) ^ 2) := by
            nlinarith [sq_nonneg (α * (f ω - a) - C₂ * (ph (c * f ω) - ph (c * a)))]
      _ ≤ _ := by rw [mul_pow C₂]; linarith
  have i2 : Integrable (fun ω => (α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a))) ^ 2) P := by
    refine (q.const_mul (2 * (1 + 9 * C₂ ^ 2))).mono' (mX.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq ω
  have i1 : Integrable (fun ω => α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a))) P := by
    refine ((integrable_const 1).add i2).mono' mX.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have := sq_abs (α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a)))
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a))| - 1)]
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * max (c * a + 1 / 2) 0 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact (ph_slope (ca a a1)).1
  have s3 : s ≤ 3 := by rw [hs]; exact (ph_slope (ca a a1)).2
  have hm := h.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
  have hq := h.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
  have k0 : 0 ≤ |K 0| * ε := by positivity
  have k1 : 0 ≤ |K 1| * ε := by positivity
  refine ⟨i1, i2, ?_, ?_⟩
  · have il : Integrable (fun ω => (α + C₂ * (s * c)) * (f ω - a)) P := i0.const_mul _
    have iq : Integrable (fun ω => C₂ * (f ω - a) ^ 2) P := q.const_mul _
    have pt : ∀ ω, α * (f ω - a) + C₂ * (ph (c * f ω) - ph (c * a)) ≤ (α + C₂ * (s * c)) * (f ω - a) + C₂ * (f ω - a) ^ 2 :=
      fun ω => by
        have h1 := (abs_le.mp (ph_expand (c * a) (c * f ω))).2
        rw [← hs] at h1
        have h2 : (c * f ω - c * a) ^ 2 ≤ (f ω - a) ^ 2 := by
          rw [← mul_sub, mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ c0 c1)
        have h3 : ph (c * f ω) - ph (c * a) ≤ s * c * (f ω - a) + (f ω - a) ^ 2 := by linarith
        have := mul_le_mul_of_nonneg_left h3 hC; linarith
    calc _ ≤ ∫ ω, ((α + C₂ * (s * c)) * (f ω - a) + C₂ * (f ω - a) ^ 2) ∂P := integral_mono i1 (il.add iq) pt
      _ = (α + C₂ * (s * c)) * (∫ ω, f ω ∂P - a) + C₂ * ∫ ω, (f ω - a) ^ 2 ∂P := by
          rw [integral_add il iq, integral_const_mul, integral_const_mul, integral_sub h.integrable (integrable_const _)]; simp
      _ ≤ (1 + 3 * C₂) * (|K 0| * ε) + C₂ * (|K 1| * ε) := by
          have b1 : |α + C₂ * (s * c)| ≤ 1 + 3 * C₂ := by
            refine (abs_add_le _ _).trans (add_le_add hα ?_)
            rw [abs_of_nonneg (by positivity)]
            have : s * c ≤ 3 * 1 := mul_le_mul s3 c1 c0 (by norm_num)
            nlinarith
          have b2 := mul_le_mul b1 hm (abs_nonneg _) (by positivity)
          rw [← abs_mul] at b2
          have b3 := mul_le_mul_of_nonneg_left hq hC
          linarith [le_abs_self ((α + C₂ * (s * c)) * (∫ ω, f ω ∂P - a))]
      _ ≤ _ := by
          have : 0 ≤ 2 * (1 + 9 * C₂ ^ 2) * (|K 1| * ε) := by positivity
          unfold Cs; linarith
  · calc _ ≤ ∫ ω, 2 * (1 + 9 * C₂ ^ 2) * (f ω - a) ^ 2 ∂P := integral_mono i2 (q.const_mul _) sq
      _ = 2 * (1 + 9 * C₂ ^ 2) * ∫ ω, (f ω - a) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ 2 * (1 + 9 * C₂ ^ 2) * (|K 1| * ε) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (1 + 3 * C₂) * (|K 0| * ε) + C₂ * (|K 1| * ε) := by positivity
          unfold Cs; linarith

/-! ### Gaussian moments -/

section gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℝ}

theorem norm_sq_Yn (hd : 0 < d) (ζ : E) : ‖ζ‖ ^ 2 = d ^ 2 + d * StepNoise.Yn d ζ := by
  unfold StepNoise.Yn; field_simp; ring

theorem norm_four (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) :
    Integrable (fun ζ : E => (‖ζ‖ ^ 2) ^ 2) (stdGaussian E) ∧
      ∫ ζ : E, (‖ζ‖ ^ 2) ^ 2 ∂stdGaussian E ≤ 2 * (1 + MM 1) * (d ^ 2) ^ 2 := by
  obtain ⟨i, hi⟩ := Yn_pow hd.le hD h16 1
  have d1 : 1 ≤ d ^ 2 := by rw [hD]; exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  have ir : Integrable (fun ζ : E => 2 * (d ^ 2) ^ 2 + 2 * d ^ 2 * StepNoise.Yn d ζ ^ (2 * 1)) (stdGaussian E) :=
    (integrable_const _).add (i.const_mul _)
  have pt : ∀ ζ : E, (‖ζ‖ ^ 2) ^ 2 ≤ 2 * (d ^ 2) ^ 2 + 2 * d ^ 2 * StepNoise.Yn d ζ ^ (2 * 1) := fun ζ => by
    rw [norm_sq_Yn hd, mul_one]; nlinarith [sq_nonneg (d ^ 2 - d * StepNoise.Yn d ζ)]
  have il : Integrable (fun ζ : E => (‖ζ‖ ^ 2) ^ 2) (stdGaussian E) := by
    refine ir.mono' (by fun_prop) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pt ζ
  refine ⟨il, (integral_mono il ir pt).trans ?_⟩
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul (2 * d ^ 2)]
  have M0 := MM_nonneg 1
  have h1 : 2 * d ^ 2 * ∫ ζ : E, StepNoise.Yn d ζ ^ (2 * 1) ∂stdGaussian E ≤ 2 * d ^ 2 * MM 1 := by gcongr
  have h2 : 2 * d ^ 2 * MM 1 ≤ 2 * (d ^ 2) ^ 2 * MM 1 := by gcongr; nlinarith
  simp only [integral_const, probReal_univ, one_smul]
  linarith

theorem norm_eight (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) :
    Integrable (fun ζ : E => (‖ζ‖ ^ 2) ^ 4) (stdGaussian E) ∧
      ∫ ζ : E, (‖ζ‖ ^ 2) ^ 4 ∂stdGaussian E ≤ 8 * (1 + MM 2) * (d ^ 2) ^ 4 := by
  obtain ⟨i, hi⟩ := Yn_pow hd.le hD h16 2
  have d1 : 1 ≤ d ^ 2 := by rw [hD]; exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  have ir : Integrable (fun ζ : E => 8 * (d ^ 2) ^ 4 + 8 * (d ^ 2) ^ 2 * StepNoise.Yn d ζ ^ (2 * 2)) (stdGaussian E) :=
    (integrable_const _).add (i.const_mul _)
  have pt : ∀ ζ : E, (‖ζ‖ ^ 2) ^ 4 ≤ 8 * (d ^ 2) ^ 4 + 8 * (d ^ 2) ^ 2 * StepNoise.Yn d ζ ^ (2 * 2) := fun ζ => by
    rw [norm_sq_Yn hd]
    generalize StepNoise.Yn d ζ = y
    have h1 : (d ^ 2 + d * y) ^ 2 ≤ 2 * ((d ^ 2) ^ 2 + (d * y) ^ 2) := by nlinarith [sq_nonneg (d ^ 2 - d * y)]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h3 : ((d ^ 2) ^ 2 + (d * y) ^ 2) ^ 2 ≤ 2 * (((d ^ 2) ^ 2) ^ 2 + ((d * y) ^ 2) ^ 2) := by
      nlinarith [sq_nonneg ((d ^ 2) ^ 2 - (d * y) ^ 2)]
    calc (d ^ 2 + d * y) ^ 4 = ((d ^ 2 + d * y) ^ 2) ^ 2 := by ring
      _ ≤ (2 * ((d ^ 2) ^ 2 + (d * y) ^ 2)) ^ 2 := h2
      _ = 4 * ((d ^ 2) ^ 2 + (d * y) ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (((d ^ 2) ^ 2) ^ 2 + ((d * y) ^ 2) ^ 2)) := by gcongr
      _ = _ := by ring
  have il : Integrable (fun ζ : E => (‖ζ‖ ^ 2) ^ 4) (stdGaussian E) := by
    refine ir.mono' (by fun_prop) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pt ζ
  refine ⟨il, (integral_mono il ir pt).trans ?_⟩
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul (8 * (d ^ 2) ^ 2)]
  have M0 := MM_nonneg 2
  have h1 : 8 * (d ^ 2) ^ 2 * ∫ ζ : E, StepNoise.Yn d ζ ^ (2 * 2) ∂stdGaussian E ≤ 8 * (d ^ 2) ^ 2 * MM 2 := by gcongr
  have h2 : 8 * (d ^ 2) ^ 2 * MM 2 ≤ 8 * (d ^ 2) ^ 4 * MM 2 := by gcongr; norm_num
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- The quadratic and quartic terms of a small Gaussian vector. -/
theorem quad_bd (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) {a m : E} (ha : ‖a‖ ≤ 1)
    (hm : ‖m‖ ≤ 1) {α β δ B c w : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hc : c ^ 2 * d ^ 2 = w) :
    Bd (stdGaussian E) (fun ζ => α - β * (‖c • ζ‖ ^ 2 - ⟪a, c • ζ⟫ ^ 2) + δ * ⟪m, c • ζ⟫ ^ 2 + B * (‖c • ζ‖ ^ 2) ^ 2)
      (α - β * w + (β + δ) * MM 1 * (w / d ^ 2) + B * (2 * (1 + MM 1)) * w ^ 2)
      (4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * (2 * (1 + MM 1)) * w ^ 2 + B ^ 2 * (8 * (1 + MM 2)) * w ^ 4)) := by
  have D0 : d ^ 2 ≠ 0 := by positivity
  have cw : c ^ 2 = w / d ^ 2 := by rw [← hc]; field_simp
  obtain ⟨i4, h4⟩ := norm_four hd hD h16
  obtain ⟨i8, h8⟩ := norm_eight hd hD h16
  obtain ⟨ia, hia⟩ := inner_pow h16 ha 1
  obtain ⟨im, him⟩ := inner_pow h16 hm 1
  obtain ⟨is, his⟩ := mean_sq (E := E) hD h16
  have in2 : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) := by
    exact (is.add (integrable_const (d ^ 2))).congr (.of_forall fun ζ => by simp)
  have hn2 : ∫ ζ : E, ‖ζ‖ ^ 2 ∂stdGaussian E = d ^ 2 := by
    rw [integral_sub in2 (integrable_const _)] at his; simp at his; linarith
  have nn : ∀ ζ : E, ‖c • ζ‖ ^ 2 = c ^ 2 * ‖ζ‖ ^ 2 := fun ζ => by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
  have ni : ∀ v ζ : E, ⟪v, c • ζ⟫ ^ 2 = c ^ 2 * ⟪v, ζ⟫ ^ (2 * 1) := fun v ζ => by rw [inner_smul_right]; ring
  have e : ∀ ζ : E, α - β * (‖c • ζ‖ ^ 2 - ⟪a, c • ζ⟫ ^ 2) + δ * ⟪m, c • ζ⟫ ^ 2 + B * (‖c • ζ‖ ^ 2) ^ 2 =
      α + (-(β * c ^ 2)) * ‖ζ‖ ^ 2 + β * c ^ 2 * ⟪a, ζ⟫ ^ (2 * 1) + δ * c ^ 2 * ⟪m, ζ⟫ ^ (2 * 1) +
        B * c ^ 4 * (‖ζ‖ ^ 2) ^ 2 := fun ζ => by rw [nn, ni, ni]; ring
  have j1 : Integrable (fun ζ : E => α + (-(β * c ^ 2)) * ‖ζ‖ ^ 2) (stdGaussian E) :=
    (integrable_const _).add (in2.const_mul _)
  have j2 : Integrable (fun ζ : E => α + (-(β * c ^ 2)) * ‖ζ‖ ^ 2 + β * c ^ 2 * ⟪a, ζ⟫ ^ (2 * 1)) (stdGaussian E) :=
    j1.add (ia.const_mul _)
  have j3 : Integrable (fun ζ : E => α + (-(β * c ^ 2)) * ‖ζ‖ ^ 2 + β * c ^ 2 * ⟪a, ζ⟫ ^ (2 * 1) +
      δ * c ^ 2 * ⟪m, ζ⟫ ^ (2 * 1)) (stdGaussian E) := j2.add (im.const_mul _)
  have j4 : Integrable (fun ζ : E => α + (-(β * c ^ 2)) * ‖ζ‖ ^ 2 + β * c ^ 2 * ⟪a, ζ⟫ ^ (2 * 1) +
      δ * c ^ 2 * ⟪m, ζ⟫ ^ (2 * 1) + B * c ^ 4 * (‖ζ‖ ^ 2) ^ 2) (stdGaussian E) := j3.add (i4.const_mul _)
  have pt : ∀ ζ : E, (α - β * (‖c • ζ‖ ^ 2 - ⟪a, c • ζ⟫ ^ 2) + δ * ⟪m, c • ζ⟫ ^ 2 + B * (‖c • ζ‖ ^ 2) ^ 2) ^ 2 ≤
      4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * c ^ 4) * (‖ζ‖ ^ 2) ^ 2 + 4 * (B ^ 2 * c ^ 8) * (‖ζ‖ ^ 2) ^ 4 := fun ζ => by
    have b : ∀ v : E, ‖v‖ ≤ 1 → ⟪v, c • ζ⟫ ^ 2 ≤ ‖c • ζ‖ ^ 2 := fun v hv => by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
      exact mul_le_of_le_one_left (norm_nonneg _) hv
    have ba := b a ha
    have bm := b m hm
    have pa := sq_nonneg ⟪a, c • ζ⟫
    have pm := sq_nonneg ⟪m, c • ζ⟫
    have e2 : 4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * c ^ 4) * (‖ζ‖ ^ 2) ^ 2 + 4 * (B ^ 2 * c ^ 8) * (‖ζ‖ ^ 2) ^ 4 =
        4 * (α ^ 2 + (β * ‖c • ζ‖ ^ 2) ^ 2 + (δ * ‖c • ζ‖ ^ 2) ^ 2 + (B * (‖c • ζ‖ ^ 2) ^ 2) ^ 2) := by rw [nn]; ring
    rw [e2]
    generalize ⟪a, c • ζ⟫ ^ 2 = x at *
    generalize ⟪m, c • ζ⟫ ^ 2 = y at *
    generalize ‖c • ζ‖ ^ 2 = z at *
    have h1 : (β * (z - x)) ^ 2 ≤ (β * z) ^ 2 := pow_le_pow_left₀ (mul_nonneg hβ (by linarith)) (by gcongr; linarith) 2
    have h2 : (δ * y) ^ 2 ≤ (δ * z) ^ 2 := pow_le_pow_left₀ (mul_nonneg hδ pm) (by gcongr) 2
    nlinarith [sq_nonneg (α + β * (z - x)), sq_nonneg (α - δ * y), sq_nonneg (α - B * z ^ 2), sq_nonneg (β * (z - x) + δ * y),
      sq_nonneg (β * (z - x) + B * z ^ 2), sq_nonneg (δ * y - B * z ^ 2)]
  have jr : Integrable (fun ζ : E => 4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * c ^ 4) * (‖ζ‖ ^ 2) ^ 2) (stdGaussian E) :=
    (integrable_const _).add (i4.const_mul _)
  have jr' : Integrable (fun ζ : E => 4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * c ^ 4) * (‖ζ‖ ^ 2) ^ 2 +
      4 * (B ^ 2 * c ^ 8) * (‖ζ‖ ^ 2) ^ 4) (stdGaussian E) := jr.add (i8.const_mul _)
  have k1 : Integrable (fun ζ : E => α - β * (‖c • ζ‖ ^ 2 - ⟪a, c • ζ⟫ ^ 2) + δ * ⟪m, c • ζ⟫ ^ 2 +
      B * (‖c • ζ‖ ^ 2) ^ 2) (stdGaussian E) := by simp only [e]; exact j4
  have k2 : Integrable (fun ζ : E => (α - β * (‖c • ζ‖ ^ 2 - ⟪a, c • ζ⟫ ^ 2) + δ * ⟪m, c • ζ⟫ ^ 2 +
      B * (‖c • ζ‖ ^ 2) ^ 2) ^ 2) (stdGaussian E) := by
    refine jr'.mono' (k1.aestronglyMeasurable.pow 2) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pt ζ
  have M1 := MM_nonneg 1
  have M2 := MM_nonneg 2
  refine ⟨k1, k2, ?_, ?_⟩
  · simp only [e]
    rw [integral_add j3 (i4.const_mul _), integral_add j2 (im.const_mul _), integral_add j1 (ia.const_mul _),
      integral_add (integrable_const _) (in2.const_mul _), integral_const_mul (-(β * c ^ 2)), integral_const_mul (β * c ^ 2),
      integral_const_mul (δ * c ^ 2), integral_const_mul (B * c ^ 4), hn2]
    have a1 := mul_le_mul_of_nonneg_left hia (by positivity : 0 ≤ β * c ^ 2)
    have a2 := mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ δ * c ^ 2)
    have a3 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ B * c ^ 4)
    have e1 : B * (2 * (1 + MM 1)) * w ^ 2 = B * c ^ 4 * (2 * (1 + MM 1) * (d ^ 2) ^ 2) := by rw [← hc]; ring
    have e2 : β * w = β * c ^ 2 * d ^ 2 := by rw [← hc]; ring
    rw [e1, e2, ← cw]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · refine (integral_mono k2 jr' pt).trans ?_
    rw [integral_add jr (i8.const_mul _), integral_add (integrable_const _) (i4.const_mul _),
      integral_const_mul (4 * ((β ^ 2 + δ ^ 2) * c ^ 4)), integral_const_mul (4 * (B ^ 2 * c ^ 8))]
    have a1 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * ((β ^ 2 + δ ^ 2) * c ^ 4))
    have a2 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 4 * (B ^ 2 * c ^ 8))
    have e1 : 4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * (2 * (1 + MM 1)) * w ^ 2 + B ^ 2 * (8 * (1 + MM 2)) * w ^ 4) =
        4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * c ^ 4) * (2 * (1 + MM 1) * (d ^ 2) ^ 2) +
          4 * (B ^ 2 * c ^ 8) * (8 * (1 + MM 2) * (d ^ 2) ^ 4) := by rw [← hc]; ring
    rw [e1]
    simp only [integral_const, probReal_univ, one_smul]
    linarith

end gauss

end RTS.DstarIncr
