import RTS.Directional.Thermometer.SplitBatchThermometer
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The thermometer at large dimension and on the collapsed manifold (paper: `prop:thermometer`(i), (ii))

`dirn c ζ` is the direction of a Gaussian vector with covariance `diag c`. Its second moment matrix is diagonal, and
the mean reading at the temperatures `T i = c i` tends to `D⁻¹ ∑ c i²`.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology

namespace RTS.ThermometerLimit

variable {ι : Type*} [Fintype ι]

/-- Independent standard normal coordinates. -/
noncomputable abbrev G (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The direction of a Gaussian vector with covariance `diag c`. -/
noncomputable def dirn (c ζ : ι → ℝ) (i : ι) : ℝ := √(c i) * ζ i / √(∑ k, c k * ζ k ^ 2)

theorem measurable_dirn (c : ι → ℝ) (i : ι) : Measurable fun ζ => dirn c ζ i := by unfold dirn; fun_prop

theorem dirn_sq {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (ζ : ι → ℝ) (i : ι) : dirn c ζ i ^ 2 = c i * ζ i ^ 2 / ∑ k, c k * ζ k ^ 2 := by
  rw [dirn, div_pow, mul_pow, sq_sqrt (hc i), sq_sqrt (sum_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _))]

theorem dirn_le {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (ζ : ι → ℝ) (i : ι) : |dirn c ζ i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, dirn_sq hc]
  exact div_le_one_of_le₀ (single_le_sum (f := fun k => c k * ζ k ^ 2) (fun k _ => mul_nonneg (hc k) (sq_nonneg _)) (mem_univ i))
    (sum_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _))

theorem integrable_pair {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (i j : ι) : Integrable (fun ζ => dirn c ζ i * dirn c ζ j) (G ι) :=
  (integrable_const (1 : ℝ)).mono' ((measurable_dirn c i).mul (measurable_dirn c j)).aestronglyMeasurable
    (.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (dirn_le hc ζ i) (abs_nonneg _) (dirn_le hc ζ j))

/-- The second moment matrix of the direction is diagonal in the eigenbasis of the covariance. -/
theorem offdiag [DecidableEq ι] (c : ι → ℝ) {i j : ι} (hij : i ≠ j) : ∫ ζ, dirn c ζ i * dirn c ζ j ∂G ι = 0 := by
  let f : ι → ℝ → ℝ := fun k x => if k = i then -x else x
  have mp : MeasurePreserving (fun (ζ : ι → ℝ) k => f k (ζ k)) (G ι) (G ι) := by
    refine measurePreserving_pi _ _ fun k => ?_
    by_cases h : k = i
    · simp only [f, h, if_true]
      exact ⟨measurable_neg, by rw [gaussianReal_map_neg]; simp⟩
    · simp only [f, h, if_false]; exact MeasurePreserving.id _
  have mF : Measurable fun ζ : ι → ℝ => dirn c ζ i * dirn c ζ j := (measurable_dirn c i).mul (measurable_dirn c j)
  have h1 := integral_map (μ := G ι) mp.measurable.aemeasurable mF.aestronglyMeasurable
  rw [mp.map_eq] at h1
  have sq : ∀ (ζ : ι → ℝ) k, f k (ζ k) ^ 2 = ζ k ^ 2 := fun ζ k => by simp only [f]; split_ifs <;> ring
  have h2 : ∀ ζ : ι → ℝ, dirn c (fun k => f k (ζ k)) i * dirn c (fun k => f k (ζ k)) j = -(dirn c ζ i * dirn c ζ j) := fun ζ => by
    simp only [dirn, sq]
    simp only [f, if_true, if_neg hij.symm]; ring
  simp only [h2, integral_neg] at h1
  linarith

/-- Mean and variance of a weighted sum of squares. -/
theorem wsum (a : ι → ℝ) : MemLp (fun ζ : ι → ℝ => ∑ i, a i * ζ i ^ 2) 2 (G ι) ∧ ∫ ζ, ∑ i, a i * ζ i ^ 2 ∂G ι = ∑ i, a i ∧
    ∫ ζ, (∑ i, a i * ζ i ^ 2 - ∑ i, a i) ^ 2 ∂G ι = 2 * ∑ i, a i ^ 2 := by
  have hX : ∀ k, HasLaw (fun y : ι → ℝ => y k) (gaussianReal 0 1) (G ι) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval (fun _ => gaussianReal 0 1) k).map_eq⟩
  have hi : iIndepFun (fun (k : ι) (y : ι → ℝ) => y k) (G ι) :=
    iIndepFun_pi (μ := fun _ => gaussianReal 0 1) (X := fun _ x => x) (fun _ => aemeasurable_id)
  have L : ∀ i ∈ Finset.univ, MemLp (fun ω : ι → ℝ => a i * ω i ^ 2) 2 (G ι) := fun i _ => (EnergyLaw.memLp_sq (hX i)).const_mul _
  have LS : MemLp (fun ω : ι → ℝ => ∑ i, a i * ω i ^ 2) 2 (G ι) := memLp_finsetSum _ L
  have hm : ∫ ω : ι → ℝ, ∑ i, a i * ω i ^ 2 ∂G ι = ∑ i, a i := by
    rw [integral_finsetSum _ fun k hk => (L k hk).integrable (by norm_num)]
    exact sum_congr rfl fun k _ => by rw [integral_const_mul, EnergyLaw.mean_sq (hX k), mul_one]
  have hv : Var[fun ω : ι → ℝ => ∑ i, a i * ω i ^ 2; G ι] = 2 * ∑ i, a i ^ 2 := by
    have := IndepFun.variance_sum (X := fun i (ω : ι → ℝ) => a i * ω i ^ 2) L fun i _ j _ hij =>
      (hi.indepFun hij).comp (φ := fun x => a i * x ^ 2) (ψ := fun x => a j * x ^ 2) (by fun_prop) (by fun_prop)
    have e : (∑ i, fun ω : ι → ℝ => a i * ω i ^ 2) = fun ω => ∑ i, a i * ω i ^ 2 := by ext ω; simp
    rw [e] at this
    rw [this, mul_sum]
    exact sum_congr rfl fun k _ => by rw [variance_const_mul, EnergyLaw.var_sq (hX k)]; ring
  refine ⟨LS, hm, ?_⟩
  rw [variance_eq_integral LS.aemeasurable, hm] at hv
  exact hv

theorem abs_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ w, |f w| ∂P ≤ √(∫ w, f w ^ 2 ∂P) := by
  refine le_sqrt_of_sq_le ?_
  have h := variance_nonneg (fun w => |f w|) P
  have ha : MemLp (fun w => |f w|) 2 P := hf.abs
  rw [variance_eq_sub ha] at h
  have e : ∫ w, ((fun w => |f w|) ^ 2) w ∂P = ∫ w, f w ^ 2 ∂P := integral_congr_ae (.of_forall fun w => by simp [sq_abs])
  rw [e] at h; linarith

/-- The mean of the reading at the temperatures `T i = c i`, given the direction. -/
noncomputable def tt (c ζ : ι → ℝ) : ℝ := ∑ i, c i * dirn c ζ i ^ 2

theorem tt_eq {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (ζ : ι → ℝ) : tt c ζ = (∑ i, c i ^ 2 * ζ i ^ 2) / ∑ i, c i * ζ i ^ 2 := by
  rw [tt, sum_div]
  exact sum_congr rfl fun i _ => by rw [dirn_sq hc]; ring

theorem measurable_tt (c : ι → ℝ) : Measurable (tt c) := by
  unfold tt; exact Finset.measurable_fun_sum _ fun i _ => ((measurable_dirn c i).pow_const 2).const_mul _

section close

variable {c : ι → ℝ} {M D : ℝ} (hc : ∀ i, 0 ≤ c i) (hM : ∀ i, c i ≤ M) (hD : 0 < D) (hs : ∑ i, c i = D)

include hc hM in
theorem tt_mem (M0 : 0 ≤ M) (ζ : ι → ℝ) : 0 ≤ tt c ζ ∧ tt c ζ ≤ M := by
  have s0 : 0 ≤ ∑ i, c i * ζ i ^ 2 := sum_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _)
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _), ?_⟩
  rw [tt_eq hc]
  refine div_le_of_le_mul₀ s0 M0 ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (mul_nonneg (hc i) (sq_nonneg (ζ i))) (sub_nonneg.mpr (hM i))]

include hc hM hD hs in
theorem close_point (M0 : 0 ≤ M) (ζ : ι → ℝ) : |tt c ζ - (∑ i, c i ^ 2) / D| ≤
    M / D * |∑ i, c i * ζ i ^ 2 - ∑ i, c i| + 1 / D * |∑ i, c i ^ 2 * ζ i ^ 2 - ∑ i, c i ^ 2| := by
  obtain ⟨t0, t1⟩ := tt_mem hc hM M0 ζ
  have e : tt c ζ * ∑ i, c i * ζ i ^ 2 = ∑ i, c i ^ 2 * ζ i ^ 2 := by
    rw [tt_eq hc]
    by_cases h : ∑ i, c i * ζ i ^ 2 = 0
    · rw [h, mul_zero]
      have z := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _)).mp h
      exact (sum_eq_zero fun i hi => by rw [sq, mul_assoc, z i hi, mul_zero]).symm
    · rw [div_mul_cancel₀ _ h]
  have e2 : tt c ζ - (∑ i, c i ^ 2) / D = -(tt c ζ / D * (∑ i, c i * ζ i ^ 2 - ∑ i, c i)) +
      1 / D * (∑ i, c i ^ 2 * ζ i ^ 2 - ∑ i, c i ^ 2) := by
    rw [← e, hs]; field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (div_nonneg t0 hD.le), abs_of_nonneg (by positivity : 0 ≤ 1 / D)]
  gcongr

include hc hM hD hs in
/-- The conditional mean reading is within `2 M √(2 M / D)` of `D⁻¹ ∑ c i²` on average. -/
theorem close (M0 : 0 ≤ M) : ∫ ζ, |tt c ζ - (∑ i, c i ^ 2) / D| ∂G ι ≤ 2 * M * √(2 * M / D) := by
  obtain ⟨L1, a1, b1⟩ := wsum c
  obtain ⟨L2, a2, b2⟩ := wsum fun i => c i ^ 2
  have M1 : MemLp (fun ζ : ι → ℝ => ∑ i, c i * ζ i ^ 2 - ∑ i, c i) 2 (G ι) := L1.sub (memLp_const _)
  have M2 : MemLp (fun ζ : ι → ℝ => ∑ i, c i ^ 2 * ζ i ^ 2 - ∑ i, c i ^ 2) 2 (G ι) := L2.sub (memLp_const _)
  have k1 := abs_mean M1
  have k2 := abs_mean M2
  rw [b1] at k1; rw [b2] at k2
  have i1 := (M1.integrable (by norm_num)).abs
  have i2 := (M2.integrable (by norm_num)).abs
  have s1 : ∑ i, c i ^ 2 ≤ M * D := by
    rw [← hs, mul_sum]; exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (hc i) (sub_nonneg.mpr (hM i))]
  have s2 : ∑ i, (c i ^ 2) ^ 2 ≤ M ^ 2 * (M * D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s1 (sq_nonneg M))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq (c i ^ 2)]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc i) (hM i) 2) (sq_nonneg _)
  have r1 : √(2 * ∑ i, c i ^ 2) ≤ D * √(2 * M / D) := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
    have : D ^ 2 * (2 * M / D) = 2 * (M * D) := by field_simp
    rw [this]; linarith
  have r2 : √(2 * ∑ i, (c i ^ 2) ^ 2) ≤ M * (D * √(2 * M / D)) := by
    rw [sqrt_le_left (by positivity), mul_pow, mul_pow, sq_sqrt (by positivity)]
    have : D ^ 2 * (2 * M / D) = 2 * (M * D) := by field_simp
    rw [this]; linarith
  have iT : Integrable (fun ζ => |tt c ζ - (∑ i, c i ^ 2) / D|) (G ι) := by
    refine ((i1.const_mul (M / D)).add (i2.const_mul (1 / D))).mono' ((measurable_tt c).sub_const _).norm.aestronglyMeasurable ?_
    exact .of_forall fun ζ => by rw [Real.norm_eq_abs, abs_abs]; exact close_point hc hM hD hs M0 ζ
  refine (integral_mono iT ((i1.const_mul (M / D)).add (i2.const_mul (1 / D))) (close_point hc hM hD hs M0)).trans ?_
  have e := integral_add (i1.const_mul (M / D)) (i2.const_mul (1 / D))
  simp only [Pi.add_apply] at e ⊢
  rw [e, integral_const_mul, integral_const_mul]
  calc _ ≤ M / D * (D * √(2 * M / D)) + 1 / D * (M * (D * √(2 * M / D))) := by
        gcongr
        · exact k1.trans r1
        · exact k2.trans r2
    _ = _ := by field_simp; ring

include hc hM hD hs in
/-- `prop:thermometer`(i), the large-`D` value. The weights `w i` are the second moments of the direction. When every
temperature is within `ε` of `c i = 1 + α i`, the mean reading `∑ w i T i` is within `ε + 2 M √(2 M / D)` of
`1 + D⁻¹ ∑ α i²`. -/
theorem mean_reading (hn : (Fintype.card ι : ℝ) = D) (M0 : 0 ≤ M) {T : ι → ℝ} {ε : ℝ} (hT : ∀ i, |T i - c i| ≤ ε) :
    |∑ i, (∫ ζ, dirn c ζ i ^ 2 ∂G ι) * T i - (1 + (∑ i, (c i - 1) ^ 2) / D)| ≤ ε + 2 * M * √(2 * M / D) := by
  have ii : ∀ i, Integrable (fun ζ => dirn c ζ i ^ 2) (G ι) := fun i => by simpa only [sq] using integrable_pair hc i i
  have w0 : ∀ i, 0 ≤ ∫ ζ, dirn c ζ i ^ 2 ∂G ι := fun i => integral_nonneg fun _ => sq_nonneg _
  have w1 : ∑ i, ∫ ζ, dirn c ζ i ^ 2 ∂G ι ≤ 1 := by
    rw [← integral_finsetSum _ fun i _ => ii i]
    have : ∀ ζ : ι → ℝ, ∑ i, dirn c ζ i ^ 2 ≤ 1 := fun ζ => by
      simp only [dirn_sq hc, ← sum_div]
      exact div_self_le_one _
    calc _ ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂G ι := integral_mono (integrable_finsetSum _ fun i _ => ii i) (integrable_const _) this
      _ = 1 := by simp
  have e1 : ∑ i, (∫ ζ, dirn c ζ i ^ 2 ∂G ι) * c i = ∫ ζ, tt c ζ ∂G ι := by
    simp only [tt]
    rw [integral_finsetSum _ fun i _ => (ii i).const_mul _]
    exact sum_congr rfl fun i _ => by rw [integral_const_mul, mul_comm]
  have e2 : 1 + (∑ i, (c i - 1) ^ 2) / D = (∑ i, c i ^ 2) / D := by
    have : ∑ i, (c i - 1) ^ 2 = ∑ i, c i ^ 2 - 2 * ∑ i, c i + Fintype.card ι := by
      rw [mul_sum, ← sum_sub_distrib, Fintype.card_eq_sum_ones]; push_cast; rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, hs, hn]; field_simp; ring
  have iT : Integrable (tt c) (G ι) := by
    unfold tt; exact integrable_finsetSum _ fun i _ => (ii i).const_mul _
  have a : |∑ i, (∫ ζ, dirn c ζ i ^ 2 ∂G ι) * T i - ∑ i, (∫ ζ, dirn c ζ i ^ 2 ∂G ι) * c i| ≤ ε := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ε0 : 0 ≤ ε ∨ IsEmpty ι := by
      rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
      · exact .inr h
      · exact .inl ((abs_nonneg _).trans (hT i))
    rcases ε0 with ε0 | h
    · calc _ ≤ ∑ i, (∫ ζ, dirn c ζ i ^ 2 ∂G ι) * ε := sum_le_sum fun i _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (w0 i)]; exact mul_le_mul_of_nonneg_left (hT i) (w0 i)
        _ = (∑ i, ∫ ζ, dirn c ζ i ^ 2 ∂G ι) * ε := by rw [sum_mul]
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right w1 ε0
        _ = ε := one_mul ε
    · rw [← hs] at hD; simp at hD
  have b : |∑ i, (∫ ζ, dirn c ζ i ^ 2 ∂G ι) * c i - (∑ i, c i ^ 2) / D| ≤ 2 * M * √(2 * M / D) := by
    rw [e1]
    have : ∫ ζ, tt c ζ ∂G ι - (∑ i, c i ^ 2) / D = ∫ ζ, (tt c ζ - (∑ i, c i ^ 2) / D) ∂G ι := by
      rw [integral_sub iT (integrable_const _)]; simp
    rw [this]
    exact (abs_integral_le_integral_abs).trans (close hc hM hD hs M0)
  rw [e2]
  calc _ ≤ _ := abs_sub_le _ (∑ i, (∫ ζ, dirn c ζ i ^ 2 ∂G ι) * c i) _
    _ ≤ _ := add_le_add a b

end close

/-! ### The spread of a reading -/

/-- Second and fourth moments of a linear combination of independent standard normals. -/
theorem lin_moments (a : ι → ℝ) : ∫ η, (∑ i, a i * η i) ^ 2 ∂G ι = ∑ i, a i ^ 2 ∧ ∫ η, (∑ i, a i * η i) ^ 4 ∂G ι = 3 * (∑ i, a i ^ 2) ^ 2 := by
  let a' : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  have m : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have e : ∀ η : ι → ℝ, inner ℝ (WithLp.toLp 2 η : EuclideanSpace ℝ ι) a' = ∑ i, a i * η i := fun η => by
    rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => by simp [a']
  have n : ‖a'‖ ^ 2 = ∑ i, a i ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have h1 := SphereMoments.gauss_sq a'
  have h2 := SphereMoments.gauss_fourth a'
  rw [← map_pi_eq_stdGaussian, integral_map m.aemeasurable (by fun_prop)] at h1 h2
  simp only [e] at h1 h2
  refine ⟨h1.trans n, h2.trans ?_⟩
  rw [← n]; ring

/-- One reading: the squared component of the velocity `v i = √(c i) η i` along the direction. -/
noncomputable def reading (c ζ η : ι → ℝ) : ℝ := (∑ i, dirn c ζ i * (√(c i) * η i)) ^ 2

theorem reading_moments {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (ζ : ι → ℝ) :
    ∫ η, reading c ζ η ∂G ι = tt c ζ ∧ ∫ η, reading c ζ η ^ 2 ∂G ι = 3 * tt c ζ ^ 2 := by
  obtain ⟨h1, h2⟩ := lin_moments fun i => dirn c ζ i * √(c i)
  have s : ∑ i, (dirn c ζ i * √(c i)) ^ 2 = tt c ζ := sum_congr rfl fun i _ => by rw [mul_pow, sq_sqrt (hc i), mul_comm]
  rw [s] at h1 h2
  simp only [mul_assoc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [← h2]
  exact integral_congr_ae (.of_forall fun η => by simp only [reading]; ring)

/-- The variance of one reading relative to the square of its mean. -/
noncomputable def relVar (c : ι → ℝ) : ℝ :=
  (∫ ζ, ∫ η, reading c ζ η ^ 2 ∂G ι ∂G ι) / (∫ ζ, ∫ η, reading c ζ η ∂G ι ∂G ι) ^ 2 - 1

/-- `prop:thermometer`(i), the spread: with bounded `c` of mean one, the relative variance of one reading tends to 2. -/
theorem spread {c : (D : ℕ) → Fin D → ℝ} {M : ℝ} (hc : ∀ D i, 0 ≤ c D i) (hM : ∀ D i, c D i ≤ M) (hs : ∀ D, ∑ i, c D i = D) :
    Tendsto (fun D => relVar (c D)) atTop (𝓝 2) := by
  have M0 : 0 ≤ M := (hc 1 0).trans (hM 1 0)
  have lim : Tendsto (fun D : ℕ => 2 * M * √(2 * M / D)) atTop (𝓝 0) := by
    have h : Tendsto (fun D : ℕ => 2 * M / (D : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have := (h.sqrt).const_mul (2 * M)
    simpa using this
  have lim2 := lim.const_mul (48 * M)
  rw [mul_zero] at lim2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim2
  filter_upwards [lim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop 0] with D hδ hD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = 2 * M * √(2 * M / D) := ⟨_, rfl⟩
  have cl := close (hc D) (hM D) hD' (hs D) M0
  rw [← hδe] at cl hδ ⊢
  obtain ⟨b, hb⟩ : ∃ b, b = (∑ i, c D i ^ 2) / D := ⟨_, rfl⟩
  rw [← hb] at cl
  have δ0 : 0 ≤ δ := by rw [hδe]; positivity
  have b1 : 1 ≤ b := by
    rw [hb, le_div_iff₀ hD', one_mul]
    have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin D => (1 : ℝ)) (c D)
    simp only [one_mul, hs, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    nlinarith
  have bM : b ≤ M := by
    rw [hb, div_le_iff₀ hD', ← hs, mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (hc D i) (sub_nonneg.mpr (hM D i))]
  have mem := tt_mem (hc D) (hM D) M0
  have iT : Integrable (tt (c D)) (G (Fin D)) := (integrable_const M).mono' (measurable_tt _).aestronglyMeasurable
    (.of_forall fun ζ => by rw [Real.norm_of_nonneg (mem ζ).1]; exact (mem ζ).2)
  have iT2 : Integrable (fun ζ => tt (c D) ζ ^ 2) (G (Fin D)) := (integrable_const (M ^ 2)).mono' ((measurable_tt _).pow_const 2).aestronglyMeasurable
    (.of_forall fun ζ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (mem ζ).1 (mem ζ).2 2)
  have iA : Integrable (fun ζ => |tt (c D) ζ - b|) (G (Fin D)) := (iT.sub (integrable_const b)).abs
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ζ, tt (c D) ζ ∂G (Fin D) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ ζ, tt (c D) ζ ^ 2 ∂G (Fin D) := ⟨_, rfl⟩
  have m1 : |m - b| ≤ δ := by
    have : m - b = ∫ ζ, (tt (c D) ζ - b) ∂G (Fin D) := by rw [integral_sub iT (integrable_const _), hm]; simp
    rw [this]; exact (abs_integral_le_integral_abs).trans cl
  have q1 : |q - b ^ 2| ≤ 2 * M * δ := by
    have : q - b ^ 2 = ∫ ζ, (tt (c D) ζ ^ 2 - b ^ 2) ∂G (Fin D) := by rw [integral_sub iT2 (integrable_const _), hq]; simp
    rw [this]
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ ζ, 2 * M * |tt (c D) ζ - b| ∂G (Fin D) := by
          refine integral_mono (iT2.sub (integrable_const _)).abs (iA.const_mul _) fun ζ => ?_
          change |tt (c D) ζ ^ 2 - b ^ 2| ≤ 2 * M * |tt (c D) ζ - b|
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith [(mem ζ).1])]
          exact mul_le_mul_of_nonneg_right (by linarith [(mem ζ).2]) (abs_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left cl (by positivity)
  have val : relVar (c D) = 3 * q / m ^ 2 - 1 := by
    simp only [relVar, (reading_moments (hc D) _).1, (reading_moments (hc D) _).2]
    rw [integral_const_mul, ← hq, ← hm]
  obtain ⟨l1, l2⟩ := abs_le.mp m1
  obtain ⟨l3, l4⟩ := abs_le.mp q1
  have mh : 1 / 2 ≤ m := by linarith
  have mM : m ≤ M := by
    rw [hm]
    calc _ ≤ ∫ _ : Fin D → ℝ, M ∂G (Fin D) := integral_mono iT (integrable_const _) fun ζ => (mem ζ).2
      _ = M := by simp
  have qm : |q - m ^ 2| ≤ 4 * M * δ := by
    have : |b ^ 2 - m ^ 2| ≤ 2 * M * δ := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith), abs_sub_comm]
      exact mul_le_mul (by linarith) m1 (abs_nonneg _) (by positivity)
    calc _ = |(q - b ^ 2) + (b ^ 2 - m ^ 2)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  rw [val, Real.norm_eq_abs, show 3 * q / m ^ 2 - 1 - 2 = 3 * (q - m ^ 2) / m ^ 2 by field_simp; ring, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity : 0 < m ^ 2), div_le_iff₀ (by positivity)]
  have m4 : 1 / 4 ≤ m ^ 2 := by nlinarith
  calc 3 * |q - m ^ 2| ≤ 3 * (4 * M * δ) := by linarith
    _ = 48 * M * δ * (1 / 4) := by ring
    _ ≤ 48 * M * δ * m ^ 2 := mul_le_mul_of_nonneg_left m4 (by positivity)

/-- The mean of `n` independent readings with a common mean `m` and relative variance `ρ` has relative variance `ρ / n`. -/
theorem averaged {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {R : Fin n → Ω → ℝ}
    {m ρ : ℝ} (h2 : ∀ k, MemLp (R k) 2 P) (hi : Pairwise fun k l => IndepFun (R k) (R l) P)
    (hv : ∀ k, Var[R k; P] = ρ * m ^ 2) : Var[fun w => (∑ k, R k w) / n; P] = ρ / n * m ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (fun w => (∑ k, R k w) / n) = fun w => (n : ℝ)⁻¹ * (∑ k, R k) w := by funext w; simp [Finset.sum_apply]; ring
  rw [e, variance_const_mul, IndepFun.variance_sum (fun k _ => h2 k) (fun k _ l _ hkl => hi hkl), sum_congr rfl fun k _ => hv k]
  simp; field_simp

/-! ### The collapsed manifold -/

open Sampler in
/-- `prop:thermometer`(ii): `u` is uniform on the unit sphere of a space `V` of dimension `k`, and the direction of the score
difference is an independent unit vector of `V` with any law `κ`. The mean reading is `D / k`. -/
theorem collapsed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] [Nontrivial V] (D : ℝ) (κ : Measure V) [IsProbabilityMeasure κ] (hκ : ∀ᵐ n ∂κ, ‖n‖ = 1) :
    ∫ n, ∫ u : Dir V, D * inner ℝ (u : V) n ^ 2 ∂unif V ∂κ = D / Module.finrank ℝ V := by
  have : ∀ᵐ n ∂κ, ∫ u : Dir V, D * inner ℝ (u : V) n ^ 2 ∂unif V = D / Module.finrank ℝ V := by
    filter_upwards [hκ] with n hn
    rw [integral_const_mul, SphereMoments.second, hn]; ring
  rw [integral_congr_ae this]; simp

end RTS.ThermometerLimit
