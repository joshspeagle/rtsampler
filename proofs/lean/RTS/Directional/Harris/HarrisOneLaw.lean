import RTS.Directional.PoissonEquation.KineticDecay

/-!
# A kernel with a drift and a small set has one stationary law (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace RTS.HarrisKernel

variable {X : Type*} [MeasurableSpace X] {T : Kernel X X} [IsMarkovKernel T] {W : X → ℝ} {lam K R : ℝ}
  {η : Measure X}

/-- A drift condition for the weight `W`, and a common part `η` of the kernel on `{W ≤ R}`. -/
structure Har (T : Kernel X X) (W : X → ℝ) (lam K R : ℝ) (η : Measure X) : Prop where
  meas : Measurable W
  one : ∀ z, 1 ≤ W z
  lam0 : 0 ≤ lam
  lam1 : lam < 1
  K0 : 0 < K
  drift : ∀ z, ∫⁻ y, ENNReal.ofReal (W y) ∂T z ≤ ENNReal.ofReal (lam * W z + K)
  big : 4 * K / (1 - lam) + 1 ≤ R
  small : ∀ z, W z ≤ R → η ≤ T z
  pos : η ≠ 0

omit [IsMarkovKernel T] in
theorem Har.int (H : Har T W lam K R η) (z : X) : Integrable W (T z) ∧ ∫ y, W y ∂T z ≤ lam * W z + K := by
  have p : 0 ≤ lam * W z + K := by
    have := mul_nonneg H.lam0 (zero_le_one.trans (H.one z)); linarith [H.K0]
  have W0 : ∀ z, 0 ≤ W z := fun z => zero_le_one.trans (H.one z)
  have i : Integrable W (T z) := ⟨H.meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall W0)).mpr ((H.drift z).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall W0) H.meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal p (H.drift z)

/-- Bounded functions at two points of the small set. -/
theorem overlap (H : Har T W lam K R η) {z z' : X} (hz : W z ≤ R) (hz' : W z' ≤ R) {g : X → ℝ} {A : ℝ}
    (mg : Measurable g) (hg : ∀ z, |g z| ≤ A) :
    |∫ y, g y ∂T z - ∫ y, g y ∂T z'| ≤ A * (2 * (1 - η.real Set.univ)) := by
  have f1 : IsFiniteMeasure η := isFiniteMeasure_of_le _ (H.small z hz)
  have b : ∀ {z}, W z ≤ R → ∫ y, g y ∂T z = ∫ y, g y ∂(T z - η) + ∫ y, g y ∂η ∧
      |∫ y, g y ∂(T z - η)| ≤ A * (1 - η.real Set.univ) := fun {z} hz => by
    have e := Measure.sub_add_cancel_of_le (H.small z hz)
    have ig : ∀ μ : Measure X, IsFiniteMeasure μ → Integrable g μ := fun μ _ =>
      Integrable.of_bound mg.aestronglyMeasurable A (.of_forall hg)
    have f2 : IsFiniteMeasure (T z - η) := isFiniteMeasure_of_le _ Measure.sub_le
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← e]
      exact integral_add_measure (ig _ f2) (ig _ f1)
    · have m : (T z - η).real Set.univ = 1 - η.real Set.univ := by
        have := congrArg (fun μ : Measure X => μ.real Set.univ) e
        beta_reduce at this
        rw [measureReal_add_apply] at this
        have p : (T z).real Set.univ = 1 := probReal_univ
        linarith
      have := norm_integral_le_of_norm_le_const (μ := T z - η) (f := g) (.of_forall hg)
      rwa [m] at this
  obtain ⟨e1, b1⟩ := b hz
  obtain ⟨e2, b2⟩ := b hz'
  rw [e1, e2]
  have x := abs_le.mp b1
  have y := abs_le.mp b2
  exact abs_le.mpr ⟨by linarith [x.1, x.2, y.1, y.2], by linarith [x.1, x.2, y.1, y.2]⟩

/-- **One step contracts weighted oscillations.** -/
theorem contraction (H : Har T W lam K R η) : ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ δ < 1 ∧ ∀ (f : X → ℝ) (A : ℝ), 0 ≤ A →
    Measurable f → (∀ z z', |f z - f z'| ≤ A * (2 + β * W z + β * W z')) →
    ∀ z z', |∫ y, f y ∂T z - ∫ y, f y ∂T z'| ≤ (1 - δ) * A * (2 + β * W z + β * W z') := by
  have l0 := H.lam0
  have l1 : 0 < 1 - lam := by linarith [H.lam1]
  have K0 := H.K0
  have hzR : ∃ z, W z ≤ R ∨ True := by
    by_contra hh; push_neg at hh
    have : IsEmpty X := ⟨fun x => (hh x).2.elim⟩
    exact H.pos (Measure.eq_zero_of_isEmpty η)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (η.real Set.univ) 1 := ⟨_, rfl⟩
  by_cases ne : ∃ z, W z ≤ R
  swap
  · -- the small set is empty: impossible by the drift
    exfalso
    push_neg at ne
    obtain ⟨z, -⟩ := hzR
    have hb : 4 * K / (1 - lam) < R := by linarith [H.big]
    have low : ∀ z, 4 * K / (1 - lam) ≤ W z := fun z => (hb.trans (ne z)).le
    have bdd : BddBelow (Set.range W) := ⟨0, by rintro _ ⟨z, rfl⟩; linarith [H.one z]⟩
    have : Nonempty X := ⟨z⟩
    obtain ⟨m, hm⟩ : ∃ m, m = ⨅ z, W z := ⟨_, rfl⟩
    have m1 : ∀ z, m ≤ W z := fun z => hm ▸ ciInf_le bdd z
    have m2 : ∀ z, m ≤ lam * W z + K := fun z => by
      obtain ⟨i, h⟩ := H.int z
      have := integral_mono (integrable_const m) i m1
      simp only [integral_const, probReal_univ, one_smul] at this
      linarith
    have m3 : 4 * K / (1 - lam) ≤ m := hm ▸ le_ciInf low
    rcases l0.eq_or_lt with l | l
    · have := m2 z; rw [← l] at this m3; norm_num at m3; linarith
    · have m4 : (m - K) / lam ≤ m := by
        conv_rhs => rw [hm]
        exact le_ciInf fun z => by rw [div_le_iff₀ l]; linarith [m2 z]
      rw [div_le_iff₀ l] at m4
      rw [div_le_iff₀ l1] at m3
      nlinarith
  obtain ⟨z₀, hz₀⟩ := ne
  have f1 : IsFiniteMeasure η := isFiniteMeasure_of_le _ (H.small z₀ hz₀)
  have ε1 : η.real Set.univ ≤ 1 := by
    have := ENNReal.toReal_mono (measure_ne_top (T z₀) _) (H.small z₀ hz₀ Set.univ)
    simpa [Measure.real] using this
  rw [min_eq_left ε1] at hε
  have ε0 : 0 < ε := by
    rw [hε, measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨Measure.measure_univ_pos.mpr H.pos, measure_lt_top _ _⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ε / (2 * K) := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  have βK : 2 * β * K = ε := by rw [hβ]; field_simp
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ((1 - lam) / 4) (min (ε / 2) (β * (1 - lam) / 8)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ (1 - lam) / 4 := by rw [hδ]; exact min_le_left _ _
  have δ2 : δ ≤ ε / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ β * (1 - lam) / 8 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β, δ, β0, δ0, by linarith, fun f A A0 mf hf z z' => ?_⟩
  have W0 : ∀ z, 0 < W z := fun z => zero_lt_one.trans_le (H.one z)
  obtain ⟨c, hc⟩ : ∃ c, ∀ z, |f z - c| ≤ A * (1 + β * W z) := by
    have : Nonempty X := ⟨z⟩
    have up : ∀ z z', f z - A * (1 + β * W z) ≤ f z' + A * (1 + β * W z') := fun z z' => by
      have := (le_abs_self _).trans (hf z z'); linarith
    have bdd : BddAbove (Set.range fun z => f z - A * (1 + β * W z)) :=
      ⟨f z + A * (1 + β * W z), by rintro _ ⟨y, rfl⟩; exact up y z⟩
    refine ⟨⨆ z, (f z - A * (1 + β * W z)), fun y => abs_le.mpr ⟨?_, ?_⟩⟩
    · have := ciSup_le fun x => up x y; linarith
    · have := le_ciSup bdd y; beta_reduce at this; linarith
  let g₁ : X → ℝ := fun z => max (-A) (min A (f z - c))
  let g₂ : X → ℝ := fun z => f z - c - g₁ z
  have m1 : Measurable g₁ := measurable_const.max (measurable_const.min (mf.sub_const c))
  have b1 : ∀ z, |g₁ z| ≤ A := fun z =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have b2 : ∀ z, |g₂ z| ≤ A * β * W z := fun z => by
    have k := abs_le.mp (hc z)
    have w := mul_nonneg (mul_nonneg A0 β0.le) (W0 z).le
    simp only [g₂, g₁]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      rcases max_cases (-A) (min A (f z - c)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      rcases min_cases A (f z - c) with ⟨e', _⟩ | ⟨e', _⟩ <;> (try rw [e']) <;> linarith
  have i1 : ∀ z, Integrable g₁ (T z) := fun z => Integrable.of_bound m1.aestronglyMeasurable A (.of_forall b1)
  have i2 : ∀ z, Integrable g₂ (T z) := fun z =>
    ((H.int z).1.const_mul (A * β)).mono' ((mf.sub_const c).sub m1).aestronglyMeasurable (.of_forall b2)
  have dec : ∀ z, ∫ y, f y ∂T z = ∫ y, g₁ y ∂T z + ∫ y, g₂ y ∂T z + c := fun z => by
    have e : f = fun z => g₁ z + g₂ z + c := by funext z; simp only [g₂]; ring
    conv_lhs => rw [e]
    have k1 : ∫ y, (g₁ y + g₂ y + c) ∂T z = ∫ y, (g₁ y + g₂ y) ∂T z + ∫ _, c ∂T z :=
      integral_add ((i1 z).add (i2 z)) (integrable_const c)
    rw [k1, integral_add (i1 z) (i2 z)]; simp
  have e2 : ∀ z, |∫ y, g₂ y ∂T z| ≤ A * β * (lam * W z + K) := fun z => by
    refine (norm_integral_le_of_norm_le (f := g₂) ((H.int z).1.const_mul (A * β)) (.of_forall b2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (H.int z).2 (mul_nonneg A0 β0.le)
  have t : |∫ y, f y ∂T z - ∫ y, f y ∂T z'| ≤ |∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z'| +
      A * β * (lam * W z + K) + A * β * (lam * W z' + K) := by
    rw [dec z, dec z']
    have x := abs_le.mp (e2 z)
    have x' := abs_le.mp (e2 z')
    have y1 := le_abs_self (∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z')
    have y2 := neg_abs_le (∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z')
    exact abs_le.mpr ⟨by linarith [x.1, x.2, x'.1, x'.2], by linarith [x.1, x.2, x'.1, x'.2]⟩
  have Wz := W0 z
  have Wz' := W0 z'
  obtain ⟨Sg, hS⟩ : ∃ Sg, Sg = W z + W z' := ⟨_, rfl⟩
  have S0 : 0 < Sg := by rw [hS]; positivity
  rcases le_or_gt R Sg with hR | hR
  · have e1 : ∀ z, |∫ y, g₁ y ∂T z| ≤ A := fun z => by
      simpa using norm_integral_le_of_norm_le_const (μ := T z) (f := g₁) (.of_forall b1)
    have e3 : |∫ y, g₁ y ∂T z - ∫ y, g₁ y ∂T z'| ≤ 2 * A := (abs_sub _ _).trans (by linarith [e1 z, e1 z'])
    have r1 : 4 * K + (1 - lam) ≤ Sg * (1 - lam) := by
      have := mul_le_mul_of_nonneg_right (H.big.trans hR) l1.le
      rwa [add_mul, div_mul_cancel₀ _ l1.ne', one_mul] at this
    have key : 2 + β * lam * Sg + 2 * β * K ≤ (1 - δ) * (2 + β * Sg) := by
      have u := mul_le_mul_of_nonneg_left r1 β0.le
      have v := mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ β * Sg)
      nlinarith
    calc _ ≤ _ := t
      _ ≤ A * (2 + β * lam * Sg + 2 * β * K) := by rw [hS]; linarith
      _ ≤ A * ((1 - δ) * (2 + β * Sg)) := mul_le_mul_of_nonneg_left key A0
      _ = _ := by rw [hS]; ring
  · have o := overlap H (z := z) (z' := z') (by linarith) (by linarith) m1 b1
    rw [← hε] at o
    have key : 2 * (1 - ε) + β * lam * Sg + 2 * β * K ≤ (1 - δ) * (2 + β * Sg) := by
      have v := mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ β * Sg)
      have p : 0 ≤ (1 - lam) * (β * Sg) := by positivity
      nlinarith
    calc _ ≤ _ := t
      _ ≤ A * (2 * (1 - ε) + β * lam * Sg + 2 * β * K) := by rw [hS]; linarith
      _ ≤ A * ((1 - δ) * (2 + β * Sg)) := mul_le_mul_of_nonneg_left key A0
      _ = _ := by rw [hS]; ring

end RTS.HarrisKernel
