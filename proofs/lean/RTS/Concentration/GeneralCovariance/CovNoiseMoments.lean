import RTS.Concentration.UniformStep.RadialLyapunovKick
import RTS.Concentration.Coordinates.AnisotropicNoiseMoments

/-!
# Moments of anisotropic kick noise in the form that one step uses (`ass:C`, constants that do not depend on the step)

The noise is `K ζ` with `tr KᵀK = D` and `‖K‖² ≤ c`. All bounds depend on `c` only, and the second and fourth moments of
`‖K ζ‖²` are at most `4 D²` and `16 D⁴` once `D` is large in terms of `c`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.StepUNoise

open Sampler NoiseMoments DstarNear DstarMoments DstarIncr CoordNoise StepNoise StepMoments

/-- The bound on the moments of order `2j` of the components of the noise. -/
noncomputable def Mc (c : ℝ) (j : ℕ) : ℝ := (2 * j)! * (2 * exp (4 * c))
noncomputable def Gc (c : ℝ) (j : ℕ) : ℝ := 4 ^ j * (4 * Mc c j)

theorem Mc_nonneg (c : ℝ) (j : ℕ) : 0 ≤ Mc c j := by unfold Mc; positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The noise is normalized and the dimension is large in terms of `c`. -/
structure Ns (K : E →L[ℝ] E) (c d : ℝ) : Prop where
  nrm : Nrm K c
  hd : 0 < d
  hD : d ^ 2 = Module.finrank ℝ E
  h16 : 16 ≤ Module.finrank ℝ E
  h4 : 4 * c ≤ d
  m1 : Mc c 1 ≤ d ^ 2
  m2 : Mc c 2 ≤ (d ^ 2) ^ 2

/-- A dimension from which on `Ns` holds. -/
noncomputable def Dc (c : ℝ) : ℝ := 16 + (4 * c) ^ 2 + Mc c 1 + Mc c 2

theorem Dc_ge (c : ℝ) : 16 ≤ Dc c := by
  have := Mc_nonneg c 1; have := Mc_nonneg c 2; have := sq_nonneg (4 * c); unfold Dc; linarith

theorem Ns.of_le {K : E →L[ℝ] E} {c d : ℝ} (h : Nrm K c) (hd : 0 ≤ d) (hD : d ^ 2 = Module.finrank ℝ E)
    (hc : Dc c ≤ d ^ 2) : Ns K c d := by
  have a1 := Mc_nonneg c 1
  have a2 := Mc_nonneg c 2
  have a3 := sq_nonneg (4 * c)
  have h1 : 16 ≤ d ^ 2 := (Dc_ge c).trans hc
  unfold Dc at hc
  refine ⟨h, ?_, hD, ?_, ?_, by linarith, ?_⟩
  · exact lt_of_le_of_ne hd fun e => by rw [← e] at h1; norm_num at h1
  · rw [hD] at h1; exact_mod_cast h1
  · exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq (by linarith) hd)
  · nlinarith

variable [MeasurableSpace E] [BorelSpace E] {K : E →L[ℝ] E} {c d : ℝ}

theorem inner_powK (h : Nrm K c) (h16 : 16 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ ≤ 1) (j : ℕ) :
    Integrable (fun ζ => ⟪v, K ζ⟫ ^ (2 * j)) (stdGaussian E) ∧ ∫ ζ, ⟪v, K ζ⟫ ^ (2 * j) ∂stdGaussian E ≤ Mc c j := by
  refine mom_of_exp (by fun_prop) (by positivity) ?_ j
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w, hw, hl⟩ : ∃ w : E, ‖w‖ = 1 ∧ ∀ ζ, |⟪v, ζ⟫| ≤ |⟪w, ζ⟫| := by
    rcases eq_or_ne v 0 with rfl | h
    · obtain ⟨w, hw⟩ := exists_norm_eq E (zero_le_one' ℝ)
      exact ⟨w, hw, fun ζ => by simp⟩
    · have n0 : 0 < ‖v‖ := norm_pos_iff.mpr h
      refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, h], fun ζ => ?_⟩
      rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos (inv_pos.mpr n0)]
      exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ n0).mpr hv)
  refine (lintegral_mono fun ζ => ?_).trans (exp_abs_innerK h hw)
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hl (K ζ)))

theorem Yn_powK (N : Ns K c d) (j : ℕ) :
    Integrable (fun ζ : E => Yn d (K ζ) ^ (2 * j)) (stdGaussian E) ∧
      ∫ ζ : E, Yn d (K ζ) ^ (2 * j) ∂stdGaussian E ≤ Mc c j := by
  have m := measurable_Yn (E := E) d
  exact mom_of_exp (m.comp K.continuous.measurable) (by positivity) (exp_abs_sqK N.nrm N.hd N.hD N.h4) j

theorem GG_momK (N : Ns K c d) {u v w : E}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (j : ℕ) : Integrable (fun ζ => GG d u v w (K ζ) ^ j) (stdGaussian E) ∧
      ∫ ζ, GG d u v w (K ζ) ^ j ∂stdGaussian E ≤ Gc c j := by
  obtain ⟨i1, m1⟩ := inner_powK N.nrm N.h16 hu j
  obtain ⟨i2, m2⟩ := inner_powK N.nrm N.h16 hv j
  obtain ⟨i3, m3⟩ := inner_powK N.nrm N.h16 hw j
  obtain ⟨i4, m4⟩ := Yn_powK N j
  have i12 : Integrable (fun ζ => ⟪u, K ζ⟫ ^ (2 * j) + ⟪v, K ζ⟫ ^ (2 * j)) (stdGaussian E) := i1.add i2
  have i123 : Integrable (fun ζ => ⟪u, K ζ⟫ ^ (2 * j) + ⟪v, K ζ⟫ ^ (2 * j) + ⟪w, K ζ⟫ ^ (2 * j)) (stdGaussian E) :=
    i12.add i3
  have i1234 : Integrable (fun ζ => ⟪u, K ζ⟫ ^ (2 * j) + ⟪v, K ζ⟫ ^ (2 * j) + ⟪w, K ζ⟫ ^ (2 * j) +
    Yn d (K ζ) ^ (2 * j)) (stdGaussian E) := i123.add i4
  have pt : ∀ ζ, GG d u v w ζ ^ j ≤ 4 ^ j * (⟪u, ζ⟫ ^ (2 * j) + ⟪v, ζ⟫ ^ (2 * j) + ⟪w, ζ⟫ ^ (2 * j) +
      Yn d ζ ^ (2 * j)) := fun ζ => by
    simp only [pow_mul, GG]
    have k : ∀ z : ℝ, 0 ≤ z → ⟪u, ζ⟫ ^ 2 ≤ z → ⟪v, ζ⟫ ^ 2 ≤ z → ⟪w, ζ⟫ ^ 2 ≤ z → Yn d ζ ^ 2 ≤ z →
        (⟪u, ζ⟫ ^ 2 + ⟪v, ζ⟫ ^ 2 + ⟪w, ζ⟫ ^ 2 + Yn d ζ ^ 2) ^ j ≤ 4 ^ j * z ^ j := fun z hz a b c e => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) j
    have p1 : 0 ≤ (⟪u, ζ⟫ ^ 2) ^ j := by positivity
    have p2 : 0 ≤ (⟪v, ζ⟫ ^ 2) ^ j := by positivity
    have p3 : 0 ≤ (⟪w, ζ⟫ ^ 2) ^ j := by positivity
    have p4 : 0 ≤ (Yn d ζ ^ 2) ^ j := by positivity
    have q : (0 : ℝ) < 4 ^ j := by positivity
    have a0 : 0 ≤ ⟪u, ζ⟫ ^ 2 := sq_nonneg _
    generalize ⟪u, ζ⟫ ^ 2 = a at *
    generalize ⟪v, ζ⟫ ^ 2 = b at *
    generalize ⟪w, ζ⟫ ^ 2 = c at *
    generalize Yn d ζ ^ 2 = e at *
    obtain ⟨z, hz⟩ : ∃ z, z = max a (max b (max c e)) := ⟨_, rfl⟩
    have cz : z = a ∨ z = b ∨ z = c ∨ z = e := by
      rw [hz]
      rcases max_choice a (max b (max c e)) with h | h
      · exact .inl h
      rw [h]
      rcases max_choice b (max c e) with h | h
      · exact .inr (.inl h)
      rw [h]
      rcases max_choice c e with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have z0 : 0 ≤ z := a0.trans (hz ▸ le_max_left a (max b (max c e)))
    refine (k z z0 (by simp [hz]) (by simp [hz]) (by simp [hz]) (by simp [hz])).trans ?_
    gcongr
    rcases cz with h | h | h | h <;> rw [h] <;> linarith
  have i0 : Integrable (fun ζ => GG d u v w (K ζ) ^ j) (stdGaussian E) := by
    refine (i1234.const_mul (4 ^ j)).mono' (((measurable_GG d u v w).comp K.continuous.measurable).pow_const
      j).aestronglyMeasurable (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (GG_nonneg _ _ _ _ _) _)]; exact pt (K ζ)
  refine ⟨i0, (integral_mono i0 (i1234.const_mul (4 ^ j)) fun ζ => pt (K ζ)).trans ?_⟩
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, Gc]
  gcongr
  linarith

theorem mean_innerK (K : E →L[ℝ] E) (v : E) :
    Integrable (fun ζ => ⟪v, K ζ⟫) (stdGaussian E) ∧ ∫ ζ, ⟪v, K ζ⟫ ∂stdGaussian E = 0 := by
  have e : (fun ζ => ⟪v, K ζ⟫) = fun ζ => ⟪K.adjoint v, ζ⟫ :=
    funext fun x => (ContinuousLinearMap.adjoint_inner_left K x v).symm
  rw [e]; exact mean_inner _

theorem mean_sqK (h : Nrm K c) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) :
    Integrable (fun ζ : E => ‖K ζ‖ ^ 2 - d ^ 2) (stdGaussian E) ∧ ∫ ζ : E, (‖K ζ‖ ^ 2 - d ^ 2) ∂stdGaussian E = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  obtain ⟨b, l, -, ls, hK⟩ := exists_diag h
  have i1 : ∀ i, Integrable (fun ζ : E => l i * ⟪b i, ζ⟫ ^ 2) (stdGaussian E) := fun i => by
    have := (ChiMoments.integrable_inner_sq (b i)).const_mul (l i)
    simpa only [real_inner_comm] using this
  have e1 : ∀ i, ∫ ζ : E, l i * ⟪b i, ζ⟫ ^ 2 ∂stdGaussian E = l i := fun i => by
    have := ChiMoments.along hn (b.norm_eq_one i)
    rw [integral_const_mul]
    simp only [real_inner_comm] at this ⊢
    rw [this, mul_one]
  have i2 : Integrable (fun ζ : E => ‖K ζ‖ ^ 2) (stdGaussian E) := by
    simp only [hK]; exact integrable_finsetSum _ fun i _ => i1 i
  have e2 : ∫ ζ : E, ‖K ζ‖ ^ 2 ∂stdGaussian E = d ^ 2 := by
    simp only [hK]; rw [integral_finsetSum _ fun i _ => i1 i]; simp only [e1]; rw [ls, hD]
  refine ⟨i2.sub (integrable_const _), ?_⟩
  rw [integral_sub i2 (integrable_const _), e2]; simp

theorem norm_fourK (N : Ns K c d) :
    Integrable (fun ζ : E => (‖K ζ‖ ^ 2) ^ 2) (stdGaussian E) ∧
      ∫ ζ : E, (‖K ζ‖ ^ 2) ^ 2 ∂stdGaussian E ≤ 4 * (d ^ 2) ^ 2 := by
  obtain ⟨i, hi⟩ := Yn_powK N 1
  have hd := N.hd
  have ir : Integrable (fun ζ : E => 2 * (d ^ 2) ^ 2 + 2 * d ^ 2 * Yn d (K ζ) ^ (2 * 1)) (stdGaussian E) :=
    (integrable_const _).add (i.const_mul _)
  have pt : ∀ ζ : E, (‖ζ‖ ^ 2) ^ 2 ≤ 2 * (d ^ 2) ^ 2 + 2 * d ^ 2 * Yn d ζ ^ (2 * 1) := fun ζ => by
    rw [norm_sq_Yn hd, mul_one]; nlinarith [sq_nonneg (d ^ 2 - d * Yn d ζ)]
  have il : Integrable (fun ζ : E => (‖K ζ‖ ^ 2) ^ 2) (stdGaussian E) := by
    refine ir.mono' (by fun_prop) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pt (K ζ)
  refine ⟨il, (integral_mono il ir fun ζ => pt (K ζ)).trans ?_⟩
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul (2 * d ^ 2)]
  have h1 : 2 * d ^ 2 * ∫ ζ : E, Yn d (K ζ) ^ (2 * 1) ∂stdGaussian E ≤ 2 * d ^ 2 * d ^ 2 := by
    gcongr; exact hi.trans N.m1
  simp only [integral_const, probReal_univ, one_smul]
  linarith

theorem norm_eightK (N : Ns K c d) :
    Integrable (fun ζ : E => (‖K ζ‖ ^ 2) ^ 4) (stdGaussian E) ∧
      ∫ ζ : E, (‖K ζ‖ ^ 2) ^ 4 ∂stdGaussian E ≤ 16 * (d ^ 2) ^ 4 := by
  obtain ⟨i, hi⟩ := Yn_powK N 2
  have hd := N.hd
  have ir : Integrable (fun ζ : E => 8 * (d ^ 2) ^ 4 + 8 * (d ^ 2) ^ 2 * Yn d (K ζ) ^ (2 * 2)) (stdGaussian E) :=
    (integrable_const _).add (i.const_mul _)
  have pt : ∀ ζ : E, (‖ζ‖ ^ 2) ^ 4 ≤ 8 * (d ^ 2) ^ 4 + 8 * (d ^ 2) ^ 2 * Yn d ζ ^ (2 * 2) := fun ζ => by
    rw [norm_sq_Yn hd]
    generalize Yn d ζ = y
    have h1 : (d ^ 2 + d * y) ^ 2 ≤ 2 * ((d ^ 2) ^ 2 + (d * y) ^ 2) := by nlinarith [sq_nonneg (d ^ 2 - d * y)]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h3 : ((d ^ 2) ^ 2 + (d * y) ^ 2) ^ 2 ≤ 2 * (((d ^ 2) ^ 2) ^ 2 + ((d * y) ^ 2) ^ 2) := by
      nlinarith [sq_nonneg ((d ^ 2) ^ 2 - (d * y) ^ 2)]
    calc (d ^ 2 + d * y) ^ 4 = ((d ^ 2 + d * y) ^ 2) ^ 2 := by ring
      _ ≤ (2 * ((d ^ 2) ^ 2 + (d * y) ^ 2)) ^ 2 := h2
      _ = 4 * ((d ^ 2) ^ 2 + (d * y) ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (((d ^ 2) ^ 2) ^ 2 + ((d * y) ^ 2) ^ 2)) := by gcongr
      _ = _ := by ring
  have il : Integrable (fun ζ : E => (‖K ζ‖ ^ 2) ^ 4) (stdGaussian E) := by
    refine ir.mono' (by fun_prop) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pt (K ζ)
  refine ⟨il, (integral_mono il ir fun ζ => pt (K ζ)).trans ?_⟩
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul (8 * (d ^ 2) ^ 2)]
  have h1 : 8 * (d ^ 2) ^ 2 * ∫ ζ : E, Yn d (K ζ) ^ (2 * 2) ∂stdGaussian E ≤ 8 * (d ^ 2) ^ 2 * (d ^ 2) ^ 2 := by
    gcongr; exact hi.trans N.m2
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- The quadratic and quartic terms of a small multiple of the noise. Only the term of size `w/D` depends on `c`. -/
theorem quad_bdK (N : Ns K c d) {a m : E} (ha : ‖a‖ ≤ 1)
    (hm : ‖m‖ ≤ 1) {α β δ B k w : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hc : k ^ 2 * d ^ 2 = w) :
    Bd (stdGaussian E) (fun ζ => α - β * (‖k • K ζ‖ ^ 2 - ⟪a, k • K ζ⟫ ^ 2) + δ * ⟪m, k • K ζ⟫ ^ 2 +
        B * (‖k • K ζ‖ ^ 2) ^ 2)
      (α - β * w + (β + δ) * Mc c 1 * (w / d ^ 2) + B * 4 * w ^ 2)
      (4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * 4 * w ^ 2 + B ^ 2 * 16 * w ^ 4)) := by
  have hd := N.hd
  have D0 : d ^ 2 ≠ 0 := by positivity
  have cw : k ^ 2 = w / d ^ 2 := by rw [← hc]; field_simp
  obtain ⟨i4, h4⟩ := norm_fourK N
  obtain ⟨i8, h8⟩ := norm_eightK N
  obtain ⟨ia, hia⟩ := inner_powK N.nrm N.h16 ha 1
  obtain ⟨im, him⟩ := inner_powK N.nrm N.h16 hm 1
  obtain ⟨is, his⟩ := mean_sqK N.nrm N.hD N.h16
  have in2 : Integrable (fun ζ : E => ‖K ζ‖ ^ 2) (stdGaussian E) := by
    exact (is.add (integrable_const (d ^ 2))).congr (.of_forall fun ζ => by simp)
  have hn2 : ∫ ζ : E, ‖K ζ‖ ^ 2 ∂stdGaussian E = d ^ 2 := by
    rw [integral_sub in2 (integrable_const _)] at his; simp at his; linarith
  have nn : ∀ ζ : E, ‖k • ζ‖ ^ 2 = k ^ 2 * ‖ζ‖ ^ 2 := fun ζ => by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
  have ni : ∀ v ζ : E, ⟪v, k • ζ⟫ ^ 2 = k ^ 2 * ⟪v, ζ⟫ ^ (2 * 1) := fun v ζ => by rw [inner_smul_right]; ring
  have e : ∀ ζ : E, α - β * (‖k • ζ‖ ^ 2 - ⟪a, k • ζ⟫ ^ 2) + δ * ⟪m, k • ζ⟫ ^ 2 + B * (‖k • ζ‖ ^ 2) ^ 2 =
      α + (-(β * k ^ 2)) * ‖ζ‖ ^ 2 + β * k ^ 2 * ⟪a, ζ⟫ ^ (2 * 1) + δ * k ^ 2 * ⟪m, ζ⟫ ^ (2 * 1) +
        B * k ^ 4 * (‖ζ‖ ^ 2) ^ 2 := fun ζ => by rw [nn, ni, ni]; ring
  have j1 : Integrable (fun ζ : E => α + (-(β * k ^ 2)) * ‖K ζ‖ ^ 2) (stdGaussian E) :=
    (integrable_const _).add (in2.const_mul _)
  have j2 : Integrable (fun ζ : E => α + (-(β * k ^ 2)) * ‖K ζ‖ ^ 2 + β * k ^ 2 * ⟪a, K ζ⟫ ^ (2 * 1)) (stdGaussian E) :=
    j1.add (ia.const_mul _)
  have j3 : Integrable (fun ζ : E => α + (-(β * k ^ 2)) * ‖K ζ‖ ^ 2 + β * k ^ 2 * ⟪a, K ζ⟫ ^ (2 * 1) +
      δ * k ^ 2 * ⟪m, K ζ⟫ ^ (2 * 1)) (stdGaussian E) := j2.add (im.const_mul _)
  have j4 : Integrable (fun ζ : E => α + (-(β * k ^ 2)) * ‖K ζ‖ ^ 2 + β * k ^ 2 * ⟪a, K ζ⟫ ^ (2 * 1) +
      δ * k ^ 2 * ⟪m, K ζ⟫ ^ (2 * 1) + B * k ^ 4 * (‖K ζ‖ ^ 2) ^ 2) (stdGaussian E) := j3.add (i4.const_mul _)
  have pt : ∀ ζ : E, (α - β * (‖k • ζ‖ ^ 2 - ⟪a, k • ζ⟫ ^ 2) + δ * ⟪m, k • ζ⟫ ^ 2 + B * (‖k • ζ‖ ^ 2) ^ 2) ^ 2 ≤
      4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * k ^ 4) * (‖ζ‖ ^ 2) ^ 2 + 4 * (B ^ 2 * k ^ 8) * (‖ζ‖ ^ 2) ^ 4 := fun ζ => by
    have b : ∀ v : E, ‖v‖ ≤ 1 → ⟪v, k • ζ⟫ ^ 2 ≤ ‖k • ζ‖ ^ 2 := fun v hv => by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
      exact mul_le_of_le_one_left (norm_nonneg _) hv
    have ba := b a ha
    have bm := b m hm
    have pa := sq_nonneg ⟪a, k • ζ⟫
    have pm := sq_nonneg ⟪m, k • ζ⟫
    have e2 : 4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * k ^ 4) * (‖ζ‖ ^ 2) ^ 2 + 4 * (B ^ 2 * k ^ 8) * (‖ζ‖ ^ 2) ^ 4 =
        4 * (α ^ 2 + (β * ‖k • ζ‖ ^ 2) ^ 2 + (δ * ‖k • ζ‖ ^ 2) ^ 2 + (B * (‖k • ζ‖ ^ 2) ^ 2) ^ 2) := by rw [nn]; ring
    rw [e2]
    generalize ⟪a, k • ζ⟫ ^ 2 = x at *
    generalize ⟪m, k • ζ⟫ ^ 2 = y at *
    generalize ‖k • ζ‖ ^ 2 = z at *
    have h1 : (β * (z - x)) ^ 2 ≤ (β * z) ^ 2 := pow_le_pow_left₀ (mul_nonneg hβ (by linarith)) (by gcongr; linarith) 2
    have h2 : (δ * y) ^ 2 ≤ (δ * z) ^ 2 := pow_le_pow_left₀ (mul_nonneg hδ pm) (by gcongr) 2
    nlinarith [sq_nonneg (α + β * (z - x)), sq_nonneg (α - δ * y), sq_nonneg (α - B * z ^ 2), sq_nonneg (β * (z - x) + δ * y),
      sq_nonneg (β * (z - x) + B * z ^ 2), sq_nonneg (δ * y - B * z ^ 2)]
  have jr : Integrable (fun ζ : E => 4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * k ^ 4) * (‖K ζ‖ ^ 2) ^ 2) (stdGaussian E) :=
    (integrable_const _).add (i4.const_mul _)
  have jr' : Integrable (fun ζ : E => 4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * k ^ 4) * (‖K ζ‖ ^ 2) ^ 2 +
      4 * (B ^ 2 * k ^ 8) * (‖K ζ‖ ^ 2) ^ 4) (stdGaussian E) := jr.add (i8.const_mul _)
  have k1 : Integrable (fun ζ : E => α - β * (‖k • K ζ‖ ^ 2 - ⟪a, k • K ζ⟫ ^ 2) + δ * ⟪m, k • K ζ⟫ ^ 2 +
      B * (‖k • K ζ‖ ^ 2) ^ 2) (stdGaussian E) := by simp only [e]; exact j4
  have k2 : Integrable (fun ζ : E => (α - β * (‖k • K ζ‖ ^ 2 - ⟪a, k • K ζ⟫ ^ 2) + δ * ⟪m, k • K ζ⟫ ^ 2 +
      B * (‖k • K ζ‖ ^ 2) ^ 2) ^ 2) (stdGaussian E) := by
    refine jr'.mono' (k1.aestronglyMeasurable.pow 2) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pt (K ζ)
  refine ⟨k1, k2, ?_, ?_⟩
  · simp only [e]
    rw [integral_add j3 (i4.const_mul _), integral_add j2 (im.const_mul _), integral_add j1 (ia.const_mul _),
      integral_add (integrable_const _) (in2.const_mul _), integral_const_mul (-(β * k ^ 2)), integral_const_mul (β * k ^ 2),
      integral_const_mul (δ * k ^ 2), integral_const_mul (B * k ^ 4), hn2]
    have a1 := mul_le_mul_of_nonneg_left hia (by positivity : 0 ≤ β * k ^ 2)
    have a2 := mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ δ * k ^ 2)
    have a3 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ B * k ^ 4)
    have e1 : B * 4 * w ^ 2 = B * k ^ 4 * (4 * (d ^ 2) ^ 2) := by rw [← hc]; ring
    have e2 : β * w = β * k ^ 2 * d ^ 2 := by rw [← hc]; ring
    rw [e1, e2, ← cw]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · refine (integral_mono k2 jr' fun ζ => pt (K ζ)).trans ?_
    rw [integral_add jr (i8.const_mul _), integral_add (integrable_const _) (i4.const_mul _),
      integral_const_mul (4 * ((β ^ 2 + δ ^ 2) * k ^ 4)), integral_const_mul (4 * (B ^ 2 * k ^ 8))]
    have a1 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * ((β ^ 2 + δ ^ 2) * k ^ 4))
    have a2 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 4 * (B ^ 2 * k ^ 8))
    have e1 : 4 * (α ^ 2 + (β ^ 2 + δ ^ 2) * 4 * w ^ 2 + B ^ 2 * 16 * w ^ 4) =
        4 * α ^ 2 + 4 * ((β ^ 2 + δ ^ 2) * k ^ 4) * (4 * (d ^ 2) ^ 2) +
          4 * (B ^ 2 * k ^ 8) * (16 * (d ^ 2) ^ 4) := by rw [← hc]; ring
    rw [e1]
    simp only [integral_const, probReal_univ, one_smul]
    linarith

end RTS.StepUNoise
