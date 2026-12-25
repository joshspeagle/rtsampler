import RTS.Directional.Harris.HarrisExistence

/-!
# Geometric ergodicity with explicit dependence of the constants (paper: `prop:gc-ergodic`)

`contract`: the argument of Hairer and Mattingly for one kernel, with constants that depend only on the drift, the level of the small set
and the mass of the common part. `ergodic`: a kernel with a drift for the weight `V` whose `n`-step kernel has a common part on a level
set of `V` has one stationary law, and the means of functions bounded by `V` converge geometrically, with constants that depend only on
the drift, `n`, the level and the mass.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace RTS.BiasHarris

open HarrisKernel HarrisLaw StepBias

variable {X : Type*} [MeasurableSpace X]

/-- The constants of one contraction. -/
noncomputable def betaC (K ε : ℝ) : ℝ := ε / (2 * K)

/-- The gain of one contraction. -/
noncomputable def deltaC (lam K ε : ℝ) : ℝ := min ((1 - lam) / 4) (min (ε / 2) (betaC K ε * (1 - lam) / 8))

theorem const_pos {lam K ε : ℝ} (l1 : lam < 1) (l0 : 0 ≤ lam) (K0 : 0 < K) (ε0 : 0 < ε) :
    0 < betaC K ε ∧ 0 < deltaC lam K ε ∧ deltaC lam K ε < 1 := by
  have b : 0 < betaC K ε := by unfold betaC; positivity
  have l : 0 < 1 - lam := by linarith
  refine ⟨b, by unfold deltaC; positivity, ?_⟩
  have : deltaC lam K ε ≤ (1 - lam) / 4 := min_le_left _ _
  linarith

/-- One step contracts weighted oscillations, with constants that depend on `lam`, `K` and a lower bound `ε` for the common mass. -/
theorem contract {T : Kernel X X} [IsMarkovKernel T] {W : X → ℝ} {lam K R ε : ℝ} {η : Measure X} (H : Har T W lam K R η) (ε0 : 0 < ε)
    (hε : ENNReal.ofReal ε ≤ η Set.univ) {f : X → ℝ} {A : ℝ} (A0 : 0 ≤ A) (mf : Measurable f)
    (hf : ∀ z z', |f z - f z'| ≤ A * (2 + betaC K ε * W z + betaC K ε * W z')) (z z' : X) :
    |∫ y, f y ∂T z - ∫ y, f y ∂T z'| ≤ (1 - deltaC lam K ε) * A * (2 + betaC K ε * W z + betaC K ε * W z') := by
  have l0 := H.lam0
  have l1 : 0 < 1 - lam := by linarith [H.lam1]
  have K0 := H.K0
  obtain ⟨β0, δ0, -⟩ := const_pos H.lam1 l0 K0 ε0
  obtain ⟨β, hβ⟩ : ∃ β, β = betaC K ε := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = deltaC lam K ε := ⟨_, rfl⟩
  rw [← hβ] at β0 hf ⊢
  rw [← hδ] at δ0 ⊢
  have βK : 2 * β * K = ε := by rw [hβ]; unfold betaC; field_simp
  have δ1 : δ ≤ (1 - lam) / 4 := by rw [hδ]; exact min_le_left _ _
  have δ2 : δ ≤ ε / 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ β * (1 - lam) / 8 := by rw [hδ, hβ]; exact (min_le_right _ _).trans (min_le_right _ _)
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
    have f1 : IsFiniteMeasure η := isFiniteMeasure_of_le _ (H.small z (by linarith))
    have hr : ε ≤ η.real Set.univ := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hε
    have key : 2 * (1 - ε) + β * lam * Sg + 2 * β * K ≤ (1 - δ) * (2 + β * Sg) := by
      have v := mul_le_mul_of_nonneg_right δ1 (by positivity : 0 ≤ β * Sg)
      have p : 0 ≤ (1 - lam) * (β * Sg) := by positivity
      nlinarith
    have o' : A * (2 * (1 - η.real Set.univ)) ≤ A * (2 * (1 - ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) A0
    calc _ ≤ _ := t
      _ ≤ A * (2 * (1 - ε) + β * lam * Sg + 2 * β * K) := by rw [hS]; linarith
      _ ≤ A * ((1 - δ) * (2 + β * Sg)) := mul_le_mul_of_nonneg_left key A0
      _ = _ := by rw [hS]; ring

/-! ### Several steps -/

instance markov_pow (T : Kernel X X) [IsMarkovKernel T] (n : ℕ) : IsMarkovKernel (T ^ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel X X))
  | succ n ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((T ^ n) ∘ₖ T))

theorem pow_apply (T : Kernel X X) (n : ℕ) (z : X) : (T ^ (n + 1)) z = (T ^ n) ∘ₘ T z := by
  rw [pow_succ]; exact Kernel.comp_apply _ _ _

theorem pow_apply' (T : Kernel X X) (n : ℕ) (z : X) : (T ^ (n + 1)) z = T ∘ₘ (T ^ n) z := by
  rw [pow_succ']; exact Kernel.comp_apply _ _ _

theorem pow_add_apply (T : Kernel X X) (m n : ℕ) (z : X) : (T ^ (m + n)) z = (T ^ m) ∘ₘ (T ^ n) z := by
  rw [pow_add]; exact Kernel.comp_apply _ _ _

/-- A drift condition for the weight `V`. -/
structure Drift (T : Kernel X X) (V : X → ℝ) (lam K : ℝ) : Prop where
  meas : Measurable V
  one : ∀ z, 1 ≤ V z
  lam0 : 0 ≤ lam
  lam1 : lam < 1
  K0 : 0 < K
  drift : ∀ z, ∫⁻ y, ENNReal.ofReal (V y) ∂T z ≤ ENNReal.ofReal (lam * V z + K)

variable {T : Kernel X X} [IsMarkovKernel T] {V : X → ℝ} {lam K : ℝ}

theorem Drift.pow (D : Drift T V lam K) (n : ℕ) (z : X) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂(T ^ n) z ≤ ENNReal.ofReal (lam ^ n * V z + K / (1 - lam)) := by
  have l1 : 0 < 1 - lam := by linarith [D.lam1]
  have l0 := D.lam0
  have K0 := D.K0
  induction n with
  | zero =>
    have : (T ^ 0) z = Measure.dirac z := Kernel.id_apply z
    rw [this, lintegral_dirac' _ D.meas.ennreal_ofReal, pow_zero, one_mul]
    exact ENNReal.ofReal_le_ofReal (by have : 0 ≤ K / (1 - lam) := by positivity
                                       linarith)
  | succ n ih =>
    rw [pow_apply', Measure.lintegral_bind T.aemeasurable D.meas.ennreal_ofReal.aemeasurable]
    calc _ ≤ ∫⁻ y, (ENNReal.ofReal lam * ENNReal.ofReal (V y) + ENNReal.ofReal K) ∂(T ^ n) z := by
          refine lintegral_mono fun y => (D.drift y).trans_eq ?_
          rw [ENNReal.ofReal_add (mul_nonneg l0 (zero_le_one.trans (D.one y))) K0.le, ENNReal.ofReal_mul l0]
      _ = ENNReal.ofReal lam * ∫⁻ y, ENNReal.ofReal (V y) ∂(T ^ n) z + ENNReal.ofReal K := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ D.meas.ennreal_ofReal]; simp
      _ ≤ ENNReal.ofReal lam * ENNReal.ofReal (lam ^ n * V z + K / (1 - lam)) + ENNReal.ofReal K := by gcongr
      _ = _ := by
          have p : 0 ≤ lam ^ n * V z + K / (1 - lam) := by
            have := mul_nonneg (pow_nonneg l0 n) (zero_le_one.trans (D.one z)); positivity
          rw [← ENNReal.ofReal_mul l0, ← ENNReal.ofReal_add (mul_nonneg l0 p) K0.le]
          congr 1; field_simp; ring

theorem Drift.int (D : Drift T V lam K) (n : ℕ) (z : X) :
    Integrable V ((T ^ n) z) ∧ ∫ y, V y ∂(T ^ n) z ≤ lam ^ n * V z + K / (1 - lam) := by
  have l1 : 0 < 1 - lam := by linarith [D.lam1]
  have K0 := D.K0
  have p : 0 ≤ lam ^ n * V z + K / (1 - lam) := by
    have := mul_nonneg (pow_nonneg D.lam0 n) (zero_le_one.trans (D.one z)); positivity
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (D.one z)
  have i : Integrable V ((T ^ n) z) := ⟨D.meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr ((D.pow n z).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall V0) D.meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal p (D.pow n z)

/-- Functions bounded by the weight are integrable, with bounded means. -/
theorem Drift.fint (D : Drift T V lam K) {f : X → ℝ} (mf : Measurable f) {A : ℝ} (hf : ∀ z, |f z| ≤ A * V z) (n : ℕ) (z : X) :
    Integrable f ((T ^ n) z) ∧ |∫ y, f y ∂(T ^ n) z| ≤ A * (lam ^ n * V z + K / (1 - lam)) := by
  obtain ⟨i, b⟩ := D.int n z
  have A0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hf z)
    exact nonneg_of_mul_nonneg_left this (zero_lt_one.trans_le (D.one z))
  refine ⟨(i.const_mul A).mono' mf.aestronglyMeasurable (.of_forall hf), ?_⟩
  refine (norm_integral_le_of_norm_le (f := f) (i.const_mul A) (.of_forall hf)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b A0

/-- A stationary law has the moment of the drift. -/
theorem Drift.moment (D : Drift T V lam K) {μ : Measure X} [IsProbabilityMeasure μ] (h : T ∘ₘ μ = μ) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂μ ≤ ENNReal.ofReal (K / (1 - lam)) := by
  have l1 : 0 < 1 - lam := by linarith [D.lam1]
  have l0 := D.lam0
  have K0 := D.K0
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (D.one z)
  have i1 : ∀ z, Integrable V (T z) ∧ ∫ y, V y ∂T z ≤ lam * V z + K := fun z => by
    have p : 0 ≤ lam * V z + K := by have := mul_nonneg l0 (V0 z); linarith
    have i : Integrable V (T z) := ⟨D.meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr ((D.drift z).trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨i, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall V0) D.meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal p (D.drift z)
  let g : ℕ → X → ℝ := fun N => {z | V z ≤ N}.indicator V
  have ms : ∀ N : ℕ, MeasurableSet {z | V z ≤ N} := fun N => measurableSet_le D.meas measurable_const
  have mg : ∀ N, Measurable (g N) := fun N => D.meas.indicator (ms N)
  have key : ∀ N : ℕ, ∫ z, g N z ∂μ ≤ K / (1 - lam) := fun N => by
    let f : X → ℝ := fun z => min (V z) N
    let f' : X → ℝ := fun z => min (N : ℝ) (lam * V z + K)
    have mf : Measurable f := D.meas.min measurable_const
    have mf' : Measurable f' := measurable_const.min ((D.meas.const_mul _).add_const _)
    have bf : ∀ z, ‖f z‖ ≤ N := fun z => by
      rw [Real.norm_of_nonneg (le_min (V0 z) N.cast_nonneg)]; exact min_le_right _ _
    have bf' : ∀ z, ‖f' z‖ ≤ N := fun z => by
      have := mul_nonneg l0 (V0 z)
      rw [Real.norm_of_nonneg (le_min N.cast_nonneg (by linarith))]; exact min_le_left _ _
    have jf : ∀ ν : Measure X, IsProbabilityMeasure ν → Integrable f ν := fun ν _ =>
      Integrable.of_bound mf.aestronglyMeasurable N (.of_forall bf)
    have jf' : Integrable f' μ := Integrable.of_bound mf'.aestronglyMeasurable N (.of_forall bf')
    have jg : Integrable (g N) μ := by
      refine Integrable.of_bound (mg N).aestronglyMeasurable N (.of_forall fun z => ?_)
      by_cases hz : V z ≤ N
      · simp only [g]; rw [Set.indicator_of_mem (show z ∈ {z | V z ≤ N} from hz), Real.norm_of_nonneg (V0 z)]; exact hz
      · simp only [g]; rw [Set.indicator_of_notMem (show z ∉ {z | V z ≤ N} from hz), norm_zero]; exact N.cast_nonneg
    have st : ∫ z, f z ∂μ = ∫ z, ∫ y, f y ∂T z ∂μ := by
      have := (comp_int (k := T) (μ := μ) (jf _ inferInstance)).2
      rwa [h] at this
    have le : ∫ z, f z ∂μ ≤ ∫ z, f' z ∂μ := by
      rw [st]
      refine integral_mono (comp_int (k := T) (μ := μ) (jf _ inferInstance)).1 jf' fun z => le_min ?_ ?_
      · have := integral_mono (jf (T z) inferInstance) (integrable_const (N : ℝ)) fun y => min_le_right (V y) (N : ℝ)
        simpa using this
      · exact (integral_mono (jf (T z) inferInstance) (i1 z).1 fun y => min_le_left _ _).trans (i1 z).2
    have pt : ∀ z, f' z - f z ≤ K - (1 - lam) * g N z := fun z => by
      by_cases hz : V z ≤ N
      · have e : g N z = V z := Set.indicator_of_mem (show z ∈ {z | V z ≤ N} from hz) _
        have a : f z = V z := min_eq_left hz
        have b : f' z ≤ lam * V z + K := min_le_right _ _
        rw [e, a]; linarith
      · have e : g N z = 0 := Set.indicator_of_notMem (show z ∉ {z | V z ≤ N} from hz) _
        have a : f z = N := min_eq_right (not_le.mp hz).le
        have b : f' z ≤ N := min_le_left _ _
        rw [e, a]; linarith
    have := integral_mono (jf'.sub (jf μ inferInstance)) ((integrable_const K).sub (jg.const_mul (1 - lam))) pt
    simp only [Pi.sub_apply] at this
    rw [integral_sub jf' (jf μ inferInstance), integral_sub (integrable_const K) (jg.const_mul _), integral_const_mul] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    rw [le_div_iff₀ l1]; linarith
  have mono : Monotone fun (N : ℕ) z => ENNReal.ofReal (g N z) := fun a b hab z => by
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hz : V z ≤ a
    · have hz' : V z ≤ b := hz.trans (by exact_mod_cast hab)
      simp only [g]
      rw [Set.indicator_of_mem (show z ∈ {z | V z ≤ (a : ℝ)} from hz), Set.indicator_of_mem (show z ∈ {z | V z ≤ (b : ℝ)} from hz')]
    · simp only [g]; rw [Set.indicator_of_notMem (show z ∉ {z | V z ≤ (a : ℝ)} from hz)]
      exact Set.indicator_nonneg (fun z _ => V0 z) z
  have sup : ∀ z, ENNReal.ofReal (V z) = ⨆ N : ℕ, ENNReal.ofReal (g N z) := fun z => by
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (Set.indicator_le_self' (fun z _ => V0 z) z))
    obtain ⟨N, hN⟩ := exists_nat_ge (V z)
    refine le_iSup_of_le N ?_
    simp only [g]; rw [Set.indicator_of_mem (show z ∈ {z | V z ≤ (N : ℝ)} from hN)]
  simp only [sup]
  rw [lintegral_iSup (fun N => (mg N).ennreal_ofReal) mono]
  refine iSup_le fun N => ?_
  have g0 : ∀ z, 0 ≤ g N z := fun z => Set.indicator_nonneg (fun z _ => V0 z) z
  have jg : Integrable (g N) μ := by
    refine Integrable.of_bound (mg N).aestronglyMeasurable N (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (g0 z)]
    by_cases hz : V z ≤ N
    · simp only [g]; rw [Set.indicator_of_mem (show z ∈ {z | V z ≤ (N : ℝ)} from hz)]; exact hz
    · simp only [g]; rw [Set.indicator_of_notMem (show z ∉ {z | V z ≤ (N : ℝ)} from hz)]; exact N.cast_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal jg (.of_forall g0)]
  exact ENNReal.ofReal_le_ofReal (key N)

theorem stat_pow {μ : Measure X} (h : T ∘ₘ μ = μ) (n : ℕ) : (T ^ n) ∘ₘ μ = μ := by
  induction n with
  | zero =>
    have : T ^ 0 = (Kernel.id : Kernel X X) := rfl
    rw [this, Measure.id_comp]
  | succ n ih =>
    have : T ^ (n + 1) = (T ^ n) ∘ₖ T := pow_succ _ _
    rw [this, ← Measure.comp_assoc, h, ih]

/-- **Geometric ergodicity with uniform constants** (paper: `prop:gc-ergodic`). The constants `C` and `ρ` depend on the drift, the number
`n₀` of steps, the level `R` and the mass `ε` of the common part, and on nothing else. -/
theorem ergodic [Nonempty X] {lam K R ε : ℝ} (l0 : 0 ≤ lam) (l1 : lam < 1) (K0 : 0 < K) (ε0 : 0 < ε) {n₀ : ℕ} (hn : 1 ≤ n₀)
    (hR : 4 * (K / (1 - lam)) / (1 - lam) + 1 ≤ R) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (T : Kernel X X) [IsMarkovKernel T] (V : X → ℝ), Drift T V lam K →
      (∃ η : Measure X, ENNReal.ofReal ε ≤ η Set.univ ∧ ∀ z, V z ≤ R → η ≤ (T ^ n₀) z) →
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ T ∘ₘ μ = μ ∧ (∀ μ' : Measure X, IsProbabilityMeasure μ' → T ∘ₘ μ' = μ' → μ' = μ) ∧
        ∫⁻ y, ENNReal.ofReal (V y) ∂μ ≤ ENNReal.ofReal (K / (1 - lam)) ∧
        ∀ f : X → ℝ, Measurable f → (∀ z, |f z| ≤ V z) → ∀ n z, |∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ| ≤ C * ρ ^ n * V z := by
  have l2 : 0 < 1 - lam := by linarith
  obtain ⟨K', hK'⟩ : ∃ K', K' = K / (1 - lam) := ⟨_, rfl⟩
  have K0' : 0 < K' := by rw [hK']; positivity
  obtain ⟨β0, δ0, δ1⟩ := const_pos l1 l0 K0' ε0
  obtain ⟨β, hβ⟩ : ∃ β, β = betaC K' ε := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = deltaC lam K' ε := ⟨_, rfl⟩
  rw [← hβ] at β0
  rw [← hδ] at δ0 δ1
  have r0 : 0 < 1 - δ := by linarith
  have n0 : (0 : ℝ) < n₀ := by exact_mod_cast hn
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (1 + K') / β * (2 + β + β * K') := ⟨_, rfl⟩
  have C0 : 0 < C₁ := by rw [hC₁]; positivity
  refine ⟨(1 - δ)⁻¹ * C₁, (1 - δ) ^ (1 / (n₀ : ℝ)), by positivity, rpow_pos_of_pos r0 _,
    rpow_lt_one r0.le (by linarith) (by positivity), fun T _ V D ⟨η, hη, hs⟩ => ?_⟩
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (D.one z)
  have lp : ∀ n : ℕ, lam ^ n ≤ 1 := fun n => pow_le_one₀ l0 l1.le
  have H : Har (T ^ n₀) V lam K' R η := by
    refine ⟨D.meas, D.one, l0, l1, K0', fun z => (D.pow n₀ z).trans (ENNReal.ofReal_le_ofReal ?_), by rw [hK']; exact hR, hs, ?_⟩
    · have : lam ^ n₀ ≤ lam := by
        have := pow_le_pow_of_le_one l0 l1.le hn; rwa [pow_one] at this
      rw [hK']; have := mul_le_mul_of_nonneg_right this (V0 z); linarith
    · rintro rfl
      simp only [Measure.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hη
      linarith
  obtain ⟨μ, pμ, st, un⟩ := stationary H
  have sT : T ∘ₘ μ = μ := by
    refine un _ inferInstance ?_
    have c : (T ^ n₀) ∘ₖ T = T ∘ₖ (T ^ n₀) := by
      have : T ^ n₀ * T = T * T ^ n₀ := (Commute.self_pow T n₀).eq.symm
      exact this
    rw [Measure.comp_assoc, c, ← Measure.comp_assoc, st]
  have mV := D.moment sT
  have iV : Integrable V μ := ⟨D.meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr (mV.trans_lt ENNReal.ofReal_lt_top)⟩
  have bV : ∫ y, V y ∂μ ≤ K' := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall V0) D.meas.aestronglyMeasurable, hK']
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) mV
  refine ⟨μ, pμ, sT, fun μ' _ h => un μ' inferInstance (stat_pow h n₀), mV, fun f mf hf n z => ?_⟩
  have hf1 : ∀ z, |f z| ≤ 1 * V z := fun z => by rw [one_mul]; exact hf z
  -- blocks of `n₀` steps
  have block : ∀ (m : ℕ) (g : X → ℝ) (A : ℝ), 0 ≤ A → Measurable g → (∃ B, ∀ z, |g z| ≤ B * V z) →
      (∀ z z', |g z - g z'| ≤ A * (2 + β * V z + β * V z')) → ∀ z z',
      |∫ y, g y ∂((T ^ n₀) ^ m) z - ∫ y, g y ∂((T ^ n₀) ^ m) z'| ≤ (1 - δ) ^ m * A * (2 + β * V z + β * V z') := by
    intro m
    induction m with
    | zero =>
      intro g A A0 mg _ hg z z'
      have e : ∀ z, ((T ^ n₀) ^ 0) z = Measure.dirac z := fun z => Kernel.id_apply z
      rw [e, e, integral_dirac' _ _ mg.stronglyMeasurable, integral_dirac' _ _ mg.stronglyMeasurable, pow_zero, one_mul]
      exact hg z z'
    | succ m ih =>
      intro g A A0 mg ⟨B, gb⟩ hg z z'
      have e : ∀ z, ∫ y, g y ∂((T ^ n₀) ^ (m + 1)) z = ∫ y, ∫ x, g x ∂(T ^ n₀) y ∂((T ^ n₀) ^ m) z := fun z => by
        rw [pow_apply']
        refine (comp_int (k := T ^ n₀) (μ := ((T ^ n₀) ^ m) z) ?_).2
        rw [← pow_apply', ← pow_mul]
        exact (D.fint mg gb _ z).1
      rw [e, e]
      have mg' : Measurable fun y => ∫ x, g x ∂(T ^ n₀) y := (mg.stronglyMeasurable.integral_kernel).measurable
      have h1 := fun y y' => contract H ε0 hη A0 mg (by rw [← hβ]; exact hg) y y'
      rw [← hβ, ← hδ] at h1
      have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (gb z)) (zero_lt_one.trans_le (D.one z))
      have h2 : ∀ y, |∫ x, g x ∂(T ^ n₀) y| ≤ B * (1 + K') * V y := fun y => by
        refine (D.fint mg gb n₀ y).2.trans ?_
        rw [mul_assoc, ← hK']
        refine mul_le_mul_of_nonneg_left ?_ B0
        have := mul_le_mul_of_nonneg_right (lp n₀) (V0 y)
        have := mul_le_mul_of_nonneg_left (D.one y) K0'.le
        linarith
      refine (ih _ ((1 - δ) * A) (mul_nonneg r0.le A0) mg' ⟨_, h2⟩ h1 z z').trans_eq ?_
      rw [pow_succ]; ring
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, g = fun z => ∫ y, f y ∂(T ^ (n % n₀)) z := ⟨_, rfl⟩
  have mg : Measurable g := by rw [hg]; exact (mf.stronglyMeasurable.integral_kernel).measurable
  have gb : ∀ z, |g z| ≤ (1 + K') * V z := fun z => by
    rw [hg]
    refine (D.fint mf hf1 _ z).2.trans ?_
    have := mul_le_mul_of_nonneg_right (lp (n % n₀)) (V0 z)
    have := mul_le_mul_of_nonneg_left (D.one z) K0'.le
    rw [← hK']; linarith
  have osc : ∀ z z', |g z - g z'| ≤ (1 + K') / β * (2 + β * V z + β * V z') := fun z z' => by
    have a := (abs_sub (g z) (g z')).trans (add_le_add (gb z) (gb z'))
    refine a.trans ?_
    have : (1 + K') / β * (2 + β * V z + β * V z') = (1 + K') / β * 2 + ((1 + K') * V z + (1 + K') * V z') := by
      field_simp; ring
    rw [this]
    have : 0 ≤ (1 + K') / β * 2 := by positivity
    linarith
  have en : ∀ z, ∫ y, f y ∂(T ^ n) z = ∫ y, g y ∂((T ^ n₀) ^ (n / n₀)) z := fun z => by
    have e : T ^ n = T ^ (n % n₀) * (T ^ n₀) ^ (n / n₀) := by
      rw [← pow_mul, ← _root_.pow_add, Nat.mod_add_div]
    have e' : (T ^ n) z = (T ^ (n % n₀)) ∘ₘ ((T ^ n₀) ^ (n / n₀)) z := by
      rw [e]; exact Kernel.comp_apply _ _ _
    rw [e', hg]
    refine (comp_int (k := T ^ (n % n₀)) (μ := ((T ^ n₀) ^ (n / n₀)) z) ?_).2
    rw [← e']
    exact (D.fint mf hf1 n z).1
  have ifμ : Integrable f μ := iV.mono' mf.aestronglyMeasurable (.of_forall hf)
  have eμ : ∫ y, f y ∂μ = ∫ z', ∫ y, f y ∂(T ^ n) z' ∂μ := by
    have s := stat_pow sT n
    have := (comp_int (k := T ^ n) (μ := μ) (by rw [s]; exact ifμ)).2
    rwa [s] at this
  have iTf : Integrable (fun z' => ∫ y, f y ∂(T ^ n) z') μ :=
    (comp_int (k := T ^ n) (μ := μ) (by rw [stat_pow sT n]; exact ifμ)).1
  have d0 : 0 ≤ (1 - δ) ^ (n / n₀) * ((1 + K') / β) := by positivity
  have main : |∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ| ≤ (1 - δ) ^ (n / n₀) * ((1 + K') / β) * (2 + β * V z + β * K') := by
    have e : ∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂μ = ∫ z', (∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂(T ^ n) z') ∂μ := by
      rw [integral_sub (integrable_const _) iTf, ← eμ]; simp
    rw [e]
    have ib : Integrable (fun z' => (1 - δ) ^ (n / n₀) * ((1 + K') / β) * (2 + β * V z + β * V z')) μ :=
      ((integrable_const _).add (iV.const_mul β)).const_mul _
    refine (norm_integral_le_of_norm_le (f := fun z' => ∫ y, f y ∂(T ^ n) z - ∫ y, f y ∂(T ^ n) z') ib
      (.of_forall fun z' => ?_)).trans ?_
    · rw [en, en]
      exact block _ g _ (by positivity) mg ⟨_, gb⟩ osc z z'
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ d0
      have k1 : ∫ z', (2 + β * V z + β * V z') ∂μ = ∫ _, (2 + β * V z) ∂μ + ∫ z', β * V z' ∂μ :=
        integral_add (integrable_const _) (iV.const_mul β)
      rw [k1, integral_const_mul]
      have := mul_le_mul_of_nonneg_left bV β0.le
      simp only [integral_const, probReal_univ, one_smul]
      linarith
  have m1 : (1 - δ) ^ (n / n₀) ≤ (1 - δ)⁻¹ * ((1 - δ) ^ (1 / (n₀ : ℝ))) ^ n := by
    rw [← rpow_natCast ((1 - δ) ^ (1 / (n₀ : ℝ))) n, ← rpow_mul r0.le, ← rpow_neg_one, ← rpow_add r0, ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_ge r0 (by linarith) ?_
    have : (n : ℝ) < n₀ * ((n / n₀ : ℕ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n hn
    rw [one_div, inv_mul_eq_div, ← sub_eq_neg_add, _root_.sub_le_iff_le_add, div_le_iff₀ n0]
    linarith
  have m2 : (1 + K') / β * (2 + β * V z + β * K') ≤ C₁ * V z := by
    rw [hC₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a := D.one z
    have b := mul_le_mul_of_nonneg_left a (mul_pos β0 K0').le
    linarith
  calc _ ≤ _ := main
    _ = (1 - δ) ^ (n / n₀) * ((1 + K') / β * (2 + β * V z + β * K')) := by ring
    _ ≤ (1 - δ) ^ (n / n₀) * (C₁ * V z) := mul_le_mul_of_nonneg_left m2 (pow_nonneg r0.le _)
    _ ≤ (1 - δ)⁻¹ * ((1 - δ) ^ (1 / (n₀ : ℝ))) ^ n * (C₁ * V z) :=
        mul_le_mul_of_nonneg_right m1 (mul_nonneg C0.le (V0 z))
    _ = _ := by ring

end RTS.BiasHarris
